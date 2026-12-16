import MikeVerification.Impl.XOnly
import MikeVerification.Impl.Gluing
import MikeVerification.Impl.SHA3

/-!
# The MIKE protocol, executable (Algorithms 1, 2, 3; §4.4–4.5)

Byte-compatible with the reference implementations (`mike_py`, `mike_rs`): the known-answer tests
in `MikeVerification.Test.KAT` check KeyGen and SharedSecret against their test vectors.

* `Prm`: the public parameters `p = c·2^f - 1`, `e` (no proofs; see `Params` for the
  mathematical version). The six parameter sets of §4.5 are `fastI` … `rigorousV`.
* `Setup` (§4.1, §4.4 `MIKE.Setup`): the Montgomery model `E_{M,0}` of `E₀' : y² = x³ - x` and
  the basis `(P₀, Q₀)` of `E_{M,0}[2^{e+2}]`. `setup` validates what it computed
  (`Setup.check`), which is what lets `Refine.Torsion.setup_spec` prove the orders.
* `keyGen` (Algorithm 1) from a secret scalar `x ≡ 3 mod 8`.
* `sharedSecret` (Algorithm 2), with the invariants of Algorithm 3 hashed with SHA3-256.
-/

namespace MikeVerification.Impl
namespace Mike
open Theta

/-- Public parameters: `p = c · 2^f - 1`, isogeny length `e ≤ f - 2`. -/
structure Prm where
  c : ℕ
  f : ℕ
  e : ℕ
deriving Repr

namespace Prm
variable (pr : Prm)

def p : ℕ := pr.c * 2 ^ pr.f - 1

/-- Byte length of an `𝔽_p` element. -/
def encLen : ℕ := (Nat.log2 pr.p + 1 + 7) / 8

end Prm

/-! ### The parameter sets of §4.5 -/

def fastI : Prm := ⟨633, 308, 228⟩
def fastIII : Prm := ⟨593, 474, 340⟩
def fastV : Prm := ⟨317, 628, 452⟩
def rigorousI : Prm := ⟨117, 374, 372⟩
def rigorousIII : Prm := ⟨77, 566, 564⟩
def rigorousV : Prm := ⟨41, 758, 756⟩

/-! ### Encodings -/

/-- `n` as `len` little-endian bytes. -/
def natToBytes (n len : ℕ) : ByteArray :=
  ⟨((List.range len).map fun k => (n / 256 ^ k % 256).toUInt8).toArray⟩

/-- Little-endian bytes as a natural number. -/
def bytesToNat (b : ByteArray) : ℕ :=
  b.toList.foldr (fun x acc => x.toNat + 256 * acc) 0

/-! ### Setup -/

/-- Data fixed by `MIKE.Setup`. -/
structure Setup (p : ℕ) where
  /-- Montgomery coefficient of `E_{M,0} ≅ E₀'`. -/
  A0 : Fp2 p
  /-- Basis of `E_{M,0}[2^{e+2}]`. -/
  P0 : Pt (Fp2 p)
  Q0 : Pt (Fp2 p)

/-- `E₀' : y² = x³ - x`. -/
def E0' (p : ℕ) : Curve (Fp2 p) := ⟨0, -1⟩

/-- First `x = 1, 2, …` such that `1 - x` is a non-square in `𝔽_p` and `P = [c]·(x, ·)` is an
`𝔽_p`-rational point of order `2^{f-1}` (`mike_py`'s `_precompute_E0_basis`). -/
def findP (pr : Prm) : ℕ → ℕ → Option (Pt (Fp2 pr.p))
  | 0, _ => none
  | fuel + 1, x =>
    let E := E0' pr.p
    -- (the recursive call is written out in each branch: Lean evaluates `let`s eagerly)
    if Fp.isSquare (1 - (x : ZMod pr.p)) then findP pr fuel (x + 1)
    else
      match E.liftX (Fp2.ofFp (x : ZMod pr.p)) with
      | none => findP pr fuel (x + 1)
      | some L =>
        let P := E.smul pr.c L
        if P.isZero || !P.y.isFp then findP pr fuel (x + 1)
        else if (E.dblIter (pr.f - 2) P).isZero then findP pr fuel (x + 1)
        else some P

/-- The setup: `⟨P, Q = [i]P⟩ = E₀'[2^{f-1}]` with `[2^{f-2}]P = (1, 0)`-side and
`[2^{f-2}]Q` above `(-1, 0)`, halved to `E₀'[2^f]`, reduced to `E₀'[2^{e+2}]`, and pushed to the
Montgomery model by `(x, y) ↦ ((x + 1)s, y s u)`, `s = 1/√2`, `u = √s`, `A = -3s` (which sends
`Q` above `(0, 0)`). -/
def setupRaw (pr : Prm) : Option (Setup pr.p) := do
  let E := E0' pr.p
  let P ← findP pr 1000 1
  let Q : Pt (Fp2 pr.p) := .some (-P.x) (Fp2.i * P.y)
  let P0 ← (E.halves 1 (-1) P).head?
  let Q0 ← (E.halves 1 (-1) Q).head?
  let P0 := E.dblIter (pr.f - pr.e - 2) P0
  let Q0 := E.dblIter (pr.f - pr.e - 2) Q0
  let r2 ← Fp2.sqrt? (2 : Fp2 pr.p)
  let s := r2⁻¹
  let u ← Fp2.sqrt? s
  let iso : Pt (Fp2 pr.p) → Pt (Fp2 pr.p)
    | .zero => .zero
    | .some x y => .some ((x + 1) * s) (y * (s * u))
  return ⟨-3 * s, iso P0, iso Q0⟩

/-- Run-time validation of a setup, with the same checks as `Curve.torsionBasis`: the curve is
non-singular, `P₀` and `Q₀` lie on it, `[2^{e+2}]P₀ = 0`, and `[2^{e+1}]P₀ ≠ 0` differs from
`[2^{e+1}]Q₀ = (0, 0)`. `Refine.Torsion.setup_spec` turns these checks into the statement that
`(P₀, Q₀)` is a basis of order `2^{e+2}` with `Q₀` above `(0, 0)`. -/
def Setup.check (pr : Prm) (S : Setup pr.p) : Bool :=
  let E := Curve.montgomery S.A0
  let P2 := E.dblIter (pr.e + 1) S.P0
  let Q2 := E.dblIter (pr.e + 1) S.Q0
  decide (S.A0 ^ 2 ≠ 4) && decide (E.onCurve S.P0) && decide (E.onCurve S.Q0) &&
    (E.dbl P2).isZero && !P2.isZero && Q2 == .some 0 0 && P2 != Q2

/-- `MIKE.Setup`: `setupRaw`, validated by `Setup.check` (`none` if a check fails; it does not
for the parameter sets of §4.5, see `Test/KAT.lean`). -/
def setup (pr : Prm) : Option (Setup pr.p) := (setupRaw pr).filter (Setup.check pr)

/-! ### KeyGen (Algorithm 1) -/

/-- Montgomery coefficient `-2(a⁴ + b⁴)/(a⁴ - b⁴)` attached to a 4-torsion point `(a : b)`. -/
def coeffOf4 {p : ℕ} (a b : Fp2 p) : Fp2 p :=
  let a4 := a ^ 4
  let b4 := b ^ 4
  let r := -2 * (a4 + b4) / (a4 - b4)
  r

/-- `NormaliseMontgomery` (Remark 4.1): of the 6 Montgomery coefficients of `E_A` and their
6 conjugates (those of `E_A^σ`), the largest for the order `(im, re)`. -/
def normalise {p : ℕ} (K : XOnly.KPt p) : Fp2 p :=
  let (a0, b0) := K
  let a1 := a0 + b0
  let b1 := a0 - b0
  let a2 := a1 * Fp2.i + b1
  let b2 := a1 + Fp2.i * b1
  let A := [coeffOf4 a0 b0, coeffOf4 a1 b1, coeffOf4 a2 b2]
  let A := A ++ A.map Neg.neg
  let A := A ++ A.map Fp2.conj
  Fp2.keyMax (A.headD 0) A

/-- Algorithm 1: the public key (normalised Montgomery coefficient of `E_A = E_{M,0}/⟨[4]K⟩`,
`K = P₀ + [x]Q₀`) of the secret scalar `x`. -/
def publicKey (pr : Prm) (S : Setup pr.p) (x : ℕ) : Fp2 pr.p :=
  let E := Curve.montgomery S.A0
  let K := E.add S.P0 (E.smul x S.Q0)
  normalise (XOnly.fourIsogenyChain S.A0 (K.x, 1) pr.e)

def encodePk (pr : Prm) (A : Fp2 pr.p) : ByteArray :=
  natToBytes A.re.val pr.encLen ++ natToBytes A.im.val pr.encLen

def decodePk (pr : Prm) (b : ByteArray) : Fp2 pr.p :=
  ⟨(bytesToNat (b.extract 0 pr.encLen) : ZMod pr.p),
   (bytesToNat (b.extract pr.encLen (2 * pr.encLen)) : ZMod pr.p)⟩

/-- Strict decoding, as `mike_rs`'s `MikePublicKey::decode`: exactly `2 · encLen` bytes, and both
coordinates canonical (`< p`). -/
def decodePk? (pr : Prm) (b : ByteArray) : Option (Fp2 pr.p) :=
  let re := bytesToNat (b.extract 0 pr.encLen)
  let im := bytesToNat (b.extract pr.encLen (2 * pr.encLen))
  if b.size = 2 * pr.encLen ∧ re < pr.p ∧ im < pr.p then some ⟨re, im⟩ else none

def encodeSk (pr : Prm) (x : ℕ) : ByteArray := natToBytes x ((pr.e + 7) / 8)

def decodeSk (b : ByteArray) : ℕ := bytesToNat b

/-- Secret-key sampling map (Alg. 1, line 1): bytes ↦ scalar `≡ 3 mod 8`, `< 2^e`. -/
def skOfBytes (pr : Prm) (b : ByteArray) : ℕ :=
  (bytesToNat b / 8 * 8 + 3) % 2 ^ pr.e

/-- `KeyGen` from a secret scalar: `(pk, sk)` as bytes. -/
def keyGen (pr : Prm) (S : Setup pr.p) (x : ℕ) : ByteArray × ByteArray :=
  (encodePk pr (publicKey pr S x), encodeSk pr x)

/-! ### SharedSecret (Algorithm 2) -/

/-- Kernel data for Alice's 4-dimensional isogeny (Theorem 4.1 with `s = (x - 1)/2`):
the Scholten basis `(P₈, Q₈)`, the diagonal basis `(Q₁₆, P₁₆)`, the gluing basis
`T₃, T₄, T₃ + T₄` (at level 32) and the chain kernel `T₃, T₄` (Alg. 2 lines 4–7, Alg. 8). -/
structure KernelData (p : ℕ) where
  sch : Pt (Fp2 p) × Pt (Fp2 p)
  diag : Pt (Fp2 p) × Pt (Fp2 p)
  glue : List (Pt (Fp2 p) × Pt (Fp2 p))
  chain : List (Pt (Fp2 p) × Pt (Fp2 p))

def kernelData (pr : Prm) (E : Curve (Fp2 pr.p)) (x : ℕ) : Option (KernelData pr.p) := do
  let s := (x - 1) / 2
  let (P, Q) ← E.torsionBasis (pr.e + 2)
  let sP := E.smul s P
  let sQ := E.smul s Q
  let chain := [(E.add sQ Q, sQ), ((E.add sP P).neg, sP.neg)]
  let d := pr.e - 3
  let P32 := E.dblIter d P
  let Q32 := E.dblIter d Q
  let sP32 := E.dblIter d sP
  let sQ32 := E.dblIter d sQ
  let glue := [(E.add sQ32 Q32, sQ32), ((E.add sP32 P32).neg, sP32.neg),
    (E.sub (E.sub (E.add sQ32 Q32) sP32) P32, E.sub sQ32 sP32)]
  let P16 := E.dbl P32
  let Q16 := E.dbl Q32
  return ⟨(E.dbl P16, E.dbl Q16), (Q16, P16), glue, chain⟩

/-- Hash of the absolute invariants. -/
def hashInvariants (pr : Prm) (J : ZMod pr.p × ZMod pr.p × ZMod pr.p × ZMod pr.p) : ByteArray :=
  let (a, b, c, d) := J
  SHA3.sha3_256 ([a, b, c, d].foldl (fun acc v => acc ++ natToBytes v.val pr.encLen)
    ByteArray.empty)

/-- The codomain theta structure of `F_A : W(E_B)² → X_AB` (Alg. 2, lines 4–12). -/
def sharedCodomain (pr : Prm) (x : ℕ) (A : Fp2 pr.p) : Option (Struct4 (ZMod pr.p)) := do
  -- line 2: reject curves defined over `𝔽_p` (Remark F.1)
  if A.isFp then none
  let E := Curve.montgomery A
  let kd ← kernelData pr E x
  -- `mike_rs` (`is_canonical_pk`): `A` must be the normalised coefficient of its curve
  -- (Remark 4.1), recomputed from the 4-torsion point `[2]P₈`.
  if normalise ((E.dbl kd.sch.1).x, 1) ≠ A then none
  let (S, T) := Gluing.gluingIsogeny E kd.sch kd.diag kd.glue kd.chain
  match T with
  | [T3, T4] => some (isogenyChain S (T3, T4) (pr.e - 3))
  | _ => none

/-- Algorithm 2 with Algorithm 3: the shared key from Alice's secret scalar and Bob's public
key, `none` on an invalid key. -/
def sharedSecret (pr : Prm) (x : ℕ) (pkB : ByteArray) : Option ByteArray :=
  (decodePk? pr pkB).bind fun A =>
    (sharedCodomain pr x A).map fun S => hashInvariants pr (absoluteInvariants S)

end Mike
end MikeVerification.Impl
