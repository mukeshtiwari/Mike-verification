import MikeVerification.Impl.Mike

/-!
# Differential-testing driver

A command-line front end to `Impl.Mike` that speaks the same line protocol as the Rust driver
used for differential testing against `mike_rs` (`scripts/difftest.py`, README):

* `kg <level> <raw_hex>` — `KeyGen` with the raw bytes as the sampled secret (clamped by
  `skOfBytes`); prints `kg ok <sk_hex> <pk_hex>`.
* `ss <level> <sk_hex> <pk_hex>` — `SharedSecret`; prints `ss ok <secret_hex>` or `ss err`.

`<level>` is `I`, `III` or `V`; the parameter family is FastMIKE, or RigorousMIKE when the
program is started with `--rigorous`. Not imported by the library: built only as the
`mike_diff` executable.
-/

open MikeVerification.Impl Mike SHA3

/-- Parameter set for a level name. -/
def levelPrm (rigorous : Bool) : String → Option Prm
  | "I" => some (if rigorous then rigorousI else fastI)
  | "III" => some (if rigorous then rigorousIII else fastIII)
  | "V" => some (if rigorous then rigorousV else fastV)
  | _ => none

/-- Answer one request (`setup` is recomputed per call; it is cheap next to the protocol). -/
def answer (rigorous : Bool) (line : String) : String :=
  match line.splitOn " " |>.filter (· ≠ "") with
  | ["kg", lvl, raw] =>
    match levelPrm rigorous lvl with
    | none => "error bad-level"
    | some pr =>
      match setup pr with
      | none => "error setup"
      | some S =>
        let x := skOfBytes pr (ofHex raw)
        let (pk, sk) := keyGen pr S x
        s!"kg ok {toHex sk} {toHex pk}"
  | ["ss", lvl, sk, pk] =>
    match levelPrm rigorous lvl with
    | none => "error bad-level"
    | some pr =>
      match sharedSecret pr (decodeSk (ofHex sk)) (ofHex pk) with
      | some s => s!"ss ok {toHex s}"
      | none => "ss err"
  | _ => "error bad-request"

def main (args : List String) : IO Unit := do
  let rigorous := args.contains "--rigorous"
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then continue
    stdout.putStrLn (answer rigorous line)
    stdout.flush
