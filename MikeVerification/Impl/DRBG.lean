import MikeVerification.Impl.Mike

/-!
# The deterministic random bit generator of the known-answer tests

The reference implementations derive the secret keys of their known-answer tests from 48-byte
seeds (`mike_rs`'s `keygen_seeded`, seeds `0x00⁴⁸` for Alice and `0x01⁴⁸` for Bob) with
`CTR_DRBG` of NIST SP 800-90A, instantiated with AES-256 and no derivation function (the
generator of the NIST post-quantum `randombytes`, crate `nist-drbg-rs`, `AesCtr256Drbg`):

* `Instantiate(entropy)`: `Key = 0²⁵⁶`, `V = 0¹²⁸`, then `Update(entropy)`;
* `Update(data)`: `V ← V + 1`, `tmp = AES_Key(V)`, three times; `tmp ← tmp ⊕ data`;
  `Key = tmp[0..32)`, `V = tmp[32..48)`;
* `Generate(n)`: `V ← V + 1`, output `AES_Key(V)` until `n` bytes are produced, then
  `Update(0³⁸⁴)`.

KeyGen draws `⌈e/8⌉` bytes and clamps them with `skOfBytes` (`keyGenSeeded`).

AES-256 follows FIPS 197; the S-box is computed from its definition (inversion in `𝔽₂₅₆`
followed by the affine map) rather than tabulated. `Test/KAT.lean` checks AES-256 on the
example of FIPS 197, Appendix C.3, and the DRBG on the secret keys of all six known-answer
vectors.
-/

namespace MikeVerification.Impl
namespace DRBG

/-! ### `𝔽₂₅₆` and the S-box -/

/-- Multiplication by `x` in `𝔽₂[x]/(x⁸ + x⁴ + x³ + x + 1)`. -/
def xtime (b : UInt8) : UInt8 := (b <<< 1) ^^^ (if b &&& 0x80 != 0 then 0x1b else 0)

/-- Multiplication in `𝔽₂₅₆`. -/
def gmul (a b : UInt8) : UInt8 := Id.run do
  let mut a := a
  let mut b := b
  let mut r : UInt8 := 0
  for _ in [0:8] do
    if b &&& 1 != 0 then r := r ^^^ a
    a := xtime a
    b := b >>> 1
  return r

def gpow (a : UInt8) : ℕ → UInt8
  | 0 => 1
  | n + 1 => gmul a (gpow a n)

def rotl8 (b : UInt8) (k : UInt8) : UInt8 := (b <<< k) ||| (b >>> (8 - k))

/-- The AES S-box: `b ↦ A(b⁻¹) ⊕ 0x63` with `0⁻¹ = 0` (`b⁻¹ = b²⁵⁴`). -/
def sboxEntry (b : UInt8) : UInt8 :=
  let i := gpow b 254
  i ^^^ rotl8 i 1 ^^^ rotl8 i 2 ^^^ rotl8 i 3 ^^^ rotl8 i 4 ^^^ 0x63

def sbox : Array UInt8 := (Array.range 256).map fun i => sboxEntry i.toUInt8

def sub (b : UInt8) : UInt8 := sbox[b.toNat]!

/-! ### AES-256 -/

/-- The 15 round keys of AES-256, as `240` bytes (FIPS 197, §5.2, `Nk = 8`, `Nr = 14`). -/
def expandKey (key : ByteArray) : Array UInt8 := Id.run do
  let rcon : Array UInt8 := #[0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40]
  let mut w : Array UInt8 := key.data
  for i in [8:60] do
    let t0 := w[4 * (i - 1)]!
    let t1 := w[4 * (i - 1) + 1]!
    let t2 := w[4 * (i - 1) + 2]!
    let t3 := w[4 * (i - 1) + 3]!
    let (t0, t1, t2, t3) :=
      if i % 8 = 0 then
        (sub t1 ^^^ rcon[i / 8 - 1]!, sub t2, sub t3, sub t0)
      else if i % 8 = 4 then (sub t0, sub t1, sub t2, sub t3)
      else (t0, t1, t2, t3)
    w := w.push (w[4 * (i - 8)]! ^^^ t0)
    w := w.push (w[4 * (i - 8) + 1]! ^^^ t1)
    w := w.push (w[4 * (i - 8) + 2]! ^^^ t2)
    w := w.push (w[4 * (i - 8) + 3]! ^^^ t3)
  return w

/-- The state is the 16 input bytes, column by column: byte `r + 4c` is row `r`, column `c`. -/
def addRoundKey (rk : Array UInt8) (r : ℕ) (s : Array UInt8) : Array UInt8 :=
  Array.ofFn (n := 16) fun j => s[j.val]! ^^^ rk[16 * r + j.val]!

def subBytes (s : Array UInt8) : Array UInt8 := s.map sub

def shiftRows (s : Array UInt8) : Array UInt8 :=
  Array.ofFn (n := 16) fun j => s[j.val % 4 + 4 * ((j.val / 4 + j.val % 4) % 4)]!

def mixColumns (s : Array UInt8) : Array UInt8 :=
  Array.ofFn (n := 16) fun j =>
    let c := 4 * (j.val / 4)
    let a (k : ℕ) := s[c + (j.val % 4 + k) % 4]!
    gmul 2 (a 0) ^^^ gmul 3 (a 1) ^^^ a 2 ^^^ a 3

/-- AES-256 encryption of one block with the expanded key `rk`. -/
def encrypt (rk : Array UInt8) (block : Array UInt8) : Array UInt8 := Id.run do
  let mut s := addRoundKey rk 0 block
  for r in [1:14] do
    s := addRoundKey rk r (mixColumns (shiftRows (subBytes s)))
  return addRoundKey rk 14 (shiftRows (subBytes s))

/-! ### `CTR_DRBG` -/

/-- State of `CTR_DRBG`: the AES-256 key and the 128-bit counter `V`. -/
structure State where
  key : ByteArray
  v : Array UInt8

/-- `V + 1 mod 2¹²⁸`, big-endian. -/
def increment (v : Array UInt8) : Array UInt8 := Id.run do
  let mut v := v
  let mut i := 16
  let mut carry := true
  while carry && i > 0 do
    i := i - 1
    let b := v[i]! + 1
    v := v.set! i b
    carry := b == 0
  return v

/-- `n` blocks of keystream from `V`, and the final `V`. -/
def keystream (key : ByteArray) (v : Array UInt8) (n : ℕ) : Array UInt8 × Array UInt8 := Id.run do
  let rk := expandKey key
  let mut v := v
  let mut out : Array UInt8 := #[]
  for _ in [0:n] do
    v := increment v
    out := out ++ encrypt rk v
  return (out, v)

/-- `CTR_DRBG_Update` with `48` bytes of provided data. -/
def update (st : State) (data : Array UInt8) : State :=
  let (tmp, _) := keystream st.key st.v 3
  let tmp := Array.ofFn (n := 48) fun j => tmp[j.val]! ^^^ data[j.val]!
  ⟨⟨tmp.extract 0 32⟩, tmp.extract 32 48⟩

/-- `CTR_DRBG_Instantiate` without derivation function and with an empty personalization
string, from `48` bytes of entropy. -/
def instantiate (entropy : ByteArray) : State :=
  update ⟨⟨Array.replicate 32 0⟩, Array.replicate 16 0⟩ entropy.data

/-- `CTR_DRBG_Generate` of `n` bytes, without additional input. -/
def generate (st : State) (n : ℕ) : ByteArray × State :=
  let (out, v) := keystream st.key st.v ((n + 15) / 16)
  (⟨out.extract 0 n⟩, update ⟨st.key, v⟩ (Array.replicate 48 0))

/-- The first `n` bytes generated from `seed`. -/
def randomBytes (seed : ByteArray) (n : ℕ) : ByteArray := (generate (instantiate seed) n).1

end DRBG

namespace Mike

/-- The secret scalar of `keygen_seeded`: `⌈e/8⌉` bytes from the DRBG, clamped. -/
def skOfSeed (pr : Prm) (seed : ByteArray) : ℕ :=
  skOfBytes pr (DRBG.randomBytes seed ((pr.e + 7) / 8))

/-- `KeyGen` from a DRBG seed, as in the known-answer tests of the reference implementations. -/
def keyGenSeeded (pr : Prm) (S : Setup pr.p) (seed : ByteArray) : ByteArray × ByteArray :=
  keyGen pr S (skOfSeed pr seed)

end Mike
end MikeVerification.Impl
