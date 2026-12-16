import MikeVerification.Math.Quaternion
import MikeVerification.Math.Invariants

/-!
# Specification layer: MIKE as a NIKE

* `ActionNIKE` — the abstract NIKE of Figure 1: a commutative monoid `M` (for MIKE: integral
  ideals of `O₀` coprime to … acting through the module action of §2) acting on a set `X` of
  public objects with base point `x₀`; keys `a`, `a • x₀`; shared object `a • (b • x₀)`.
  Correctness (`ActionNIKE.correct`) is commutativity.
* `InvNIKE` — the shape of MIKE (§4.2): the shared object is only computed up to
  isomorphism (the abelian fourfold `X_AB`, from a Kani diagram), and the shared key is an
  isomorphism invariant of it (`J_MIKE`, Definition 4.3). Correctness follows from two
  hypotheses, bundled in `InvNIKE.Hyp`: the two parties' codomains are isomorphic
  (commutativity of the module action) and the invariant is an isomorphism invariant
  (Theorem 4.2 with Lemma H.4).
* `hashedKey` — the hashed NIKE of §4.4, `MIKE.SharedKey`, with its symmetry theorem.

The concrete instantiation with the executable `Impl.Mike.sharedSecret` is
`MikeVerification.Refine.Protocol.mike_correct`.
-/

namespace MikeVerification.Spec

/-! ### Figure 1: NIKE from a commutative action -/

/-- A NIKE from a commutative monoid action. -/
structure ActionNIKE (M X : Type*) [CommMonoid M] [MulAction M X] where
  x₀ : X

namespace ActionNIKE
variable {M X : Type*} [CommMonoid M] [MulAction M X] (N : ActionNIKE M X)

def keyGen (a : M) : X := a • N.x₀

/-- The shared object computed from a secret `a` and a public key. -/
def shared (a : M) (pk : X) : X := a • pk

/-- Correctness: both parties compute the same object. -/
theorem correct (a b : M) : shared a (N.keyGen b) = shared b (N.keyGen a) := by
  simp only [shared, keyGen, smul_smul, mul_comm]

end ActionNIKE

/-! ### NIKE with a shared object up to isomorphism, keyed by an invariant -/

/-- An abstract NIKE whose shared value is an invariant of a shared object. -/
structure InvNIKE (SK PK Obj K : Type*) where
  keyGen : SK → PK
  /-- The shared object (`⊥` on invalid inputs, Alg. 2 line 2). -/
  sharedObj : SK → PK → Option Obj
  /-- The shared key derived from the object. -/
  key : Obj → K

namespace InvNIKE
variable {SK PK Obj K : Type*} (N : InvNIKE SK PK Obj K)

def shared (sk : SK) (pk : PK) : Option K := (N.sharedObj sk pk).map N.key

/-- The hypotheses under which the NIKE is correct. -/
structure Hyp (Iso : Obj → Obj → Prop) (valid : SK → Prop) : Prop where
  /-- Commutativity: honest parties obtain isomorphic shared objects. -/
  commute : ∀ a b, valid a → valid b →
    ∃ X Y, N.sharedObj a (N.keyGen b) = some X ∧ N.sharedObj b (N.keyGen a) = some Y ∧ Iso X Y
  /-- The key is an isomorphism invariant. -/
  key_iso : ∀ X Y, Iso X Y → N.key X = N.key Y

/-- **Correctness**: honest parties agree on a (non-`⊥`) shared key. -/
theorem correct {Iso : Obj → Obj → Prop} {valid : SK → Prop} (H : N.Hyp Iso valid)
    {a b : SK} (ha : valid a) (hb : valid b) :
    N.shared a (N.keyGen b) = N.shared b (N.keyGen a) ∧ (N.shared a (N.keyGen b)).isSome := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := H.commute a b ha hb
  simp [shared, hX, hY, H.key_iso X Y hXY]

end InvNIKE

/-! ### §4.4: the hashed NIKE `MIKE.SharedKey` -/

section Hashed
variable {ID PK SK K Out : Type*} [LinearOrder ID]

/-- `MIKE.SharedKey(id₁, pk₁, id₂, sk₂)` (with `pk₂` the public key of `sk₂`):
`k ← SharedSecret(sk₂, pk₁)`; error if `k = ⊥` or `id₁ = id₂`; otherwise `KDF` on the
identities and public keys in increasing order of identity. -/
def hashedKey (shared : SK → PK → Option K) (KDF : ID → ID → PK → PK → K → Out)
    (id₁ : ID) (pk₁ : PK) (id₂ : ID) (pk₂ : PK) (sk₂ : SK) : Option Out :=
  if id₁ = id₂ then none
  else (shared sk₂ pk₁).map fun k =>
    if id₁ < id₂ then KDF id₁ id₂ pk₁ pk₂ k else KDF id₂ id₁ pk₂ pk₁ k

/-- **Correctness of the hashed NIKE**: from correctness of `SharedSecret`, parties `A` and
`B` derive the same key. -/
theorem hashedKey_symm (shared : SK → PK → Option K) (KDF : ID → ID → PK → PK → K → Out)
    {idA idB : ID} {skA skB : SK} {pkA pkB : PK} (h : shared skA pkB = shared skB pkA) :
    hashedKey shared KDF idB pkB idA pkA skA = hashedKey shared KDF idA pkA idB pkB skB := by
  unfold hashedKey
  rw [h]
  by_cases hid : idA = idB
  · simp [hid]
  · have h' : ¬ idB = idA := Ne.symm hid
    simp only [hid, h', ↓reduceIte]
    congr 1
    funext k
    rcases lt_trichotomy idA idB with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · exact absurd heq hid
    · simp [hgt, not_lt.mpr hgt.le]

end Hashed

end MikeVerification.Spec
