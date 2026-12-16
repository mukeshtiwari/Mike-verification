/-!
# SHA3-256 (FIPS 202)

Used only to hash the absolute MIKE invariants into the 32-byte shared key, as the reference
implementations do (`mike_py`'s `_hash_moduli_invariants`). Straightforward Keccak-f[1600]
on 25 little-endian 64-bit lanes; rate 136 bytes, domain-separation byte `0x06`.
Checked against the FIPS 202 test vectors in `MikeVerification.Test.KAT`.
-/

namespace MikeVerification.Impl.SHA3

def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

def rotc : Array UInt64 := #[1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43,
  62, 18, 39, 61, 20, 44]

def piln : Array Nat := #[10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20,
  14, 22, 9, 6, 1]

def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- One round of Keccak-f[1600]. -/
def round (st : Array UInt64) (rc : UInt64) : Array UInt64 := Id.run do
  let mut st := st
  -- θ
  let bc : Array UInt64 := (Array.range 5).map fun i =>
    st[i]! ^^^ st[i + 5]! ^^^ st[i + 10]! ^^^ st[i + 15]! ^^^ st[i + 20]!
  for i in [0:5] do
    let t := bc[(i + 4) % 5]! ^^^ rotl bc[(i + 1) % 5]! 1
    for j in [0:5] do
      st := st.set! (5 * j + i) (st[5 * j + i]! ^^^ t)
  -- ρ and π
  let mut t := st[1]!
  for i in [0:24] do
    let j := piln[i]!
    let b := st[j]!
    st := st.set! j (rotl t rotc[i]!)
    t := b
  -- χ
  for j in [0:5] do
    let row : Array UInt64 := (Array.range 5).map fun i => st[5 * j + i]!
    for i in [0:5] do
      st := st.set! (5 * j + i) (row[i]! ^^^ ((~~~ row[(i + 1) % 5]!) &&& row[(i + 2) % 5]!))
  -- ι
  st := st.set! 0 (st[0]! ^^^ rc)
  return st

def keccakF (st : Array UInt64) : Array UInt64 := roundConstants.foldl round st

/-- XOR a 136-byte block into the state. -/
def absorbBlock (st : Array UInt64) (blk : ByteArray) : Array UInt64 := Id.run do
  let mut st := st
  for l in [0:17] do
    let mut w : UInt64 := 0
    for b in [0:8] do
      w := w ||| ((blk.get! (8 * l + b)).toUInt64 <<< (8 * b).toUInt64)
    st := st.set! l (st[l]! ^^^ w)
  return keccakF st

/-- SHA3-256. -/
def sha3_256 (msg : ByteArray) : ByteArray := Id.run do
  let rate := 136
  -- pad10*1 with the SHA3 domain bits `01`
  let padLen := rate - msg.size % rate
  let mut m := msg
  if padLen = 1 then
    m := m.push 0x86
  else
    m := m.push 0x06
    for _ in [0:padLen - 2] do
      m := m.push 0
    m := m.push 0x80
  let mut st : Array UInt64 := Array.replicate 25 0
  for k in [0:m.size / rate] do
    st := absorbBlock st (m.extract (k * rate) (k * rate + rate))
  let mut out := ByteArray.empty
  for l in [0:4] do
    for b in [0:8] do
      out := out.push ((st[l]! >>> (8 * b).toUInt64).toUInt8)
  return out

/-- Lower-case hexadecimal. -/
def toHex (b : ByteArray) : String :=
  let d := "0123456789abcdef".toList
  String.ofList (b.toList.flatMap fun x => [d[(x / 16).toNat]!, d[(x % 16).toNat]!])

/-- Parse lower-case hexadecimal (invalid digits read as 0). -/
def ofHex (s : String) : ByteArray :=
  let v (c : Char) : UInt8 :=
    if '0' ≤ c ∧ c ≤ '9' then (c.toNat - '0'.toNat).toUInt8
    else if 'a' ≤ c ∧ c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt8 else 0
  let rec go : List Char → List UInt8
    | a :: b :: r => (16 * v a + v b) :: go r
    | _ => []
  ⟨(go s.toList).toArray⟩

end MikeVerification.Impl.SHA3
