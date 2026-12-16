import Mathlib.GroupTheory.Perm.List
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# MIKE invariants (§4.3, Appendix H)

* `IMIKE a` — Definition 4.2: ten quadratic forms in the theta null point `a = θ(0_X)`;
* `SMIKE` — the permutation group `⟨(4 5)(6 7)(8 9), (1 7 9 8 4 2)(3 6 5)⟩ ⊂ S₉ ⊂ S₁₀`
  (Definition H.1); every element fixes `0`;
* `JMIKE I` — Definition 4.3: the power sums `J_k = Σ_{i=1}^9 I_i^k`, a point of the weighted
  projective space `P(1,2,3,4,5)`;
* Lemma H.4 (`JMIKE_congr`): if `I = u · σ(I')` with `σ ∈ SMIKE` (the conclusion of
  Theorem 4.2 for `X ≅ X'`), then `J(I)` and `J(I')` are the same weighted-projective point;
* Algorithm 3 (`alg3`) computes `J` normalised by `J₁ / 3 = I₀`, when that relation holds
  (`alg3_eq`).
* `NullRel a` — Lemma H.5: the `[i]`-symmetry of the theta null point and the quadrics
  `F₁, …, F₆` vanishing on it.

Theorem 4.2 and Theorem 4.3 themselves (the invariants *determine* the isomorphism class)
are not proved here; Theorem 4.2's forward direction is an explicit hypothesis of the
correctness theorem in `Spec/Protocol.lean`, see `Trusted/Axioms.lean`.
-/

namespace MikeVerification.Math.Invariants

open Finset

variable {F : Type*}

/-! ### Definition 4.2 -/

section CommRing
variable [CommRing F]

/-- The MIKE invariants `I_MIKE(X) = (I₀ : … : I₉)` of the theta null point `(a₀ : … : a₁₅)`. -/
def IMIKE (a : Fin 16 → F) : Fin 10 → F :=
  ![(a 0 + a 6 + a 9 + a 15) ^ 2, (a 0 - a 6 + a 9 - a 15) ^ 2,
    (a 0 + a 6 - a 9 - a 15) ^ 2, (a 0 - a 6 - a 9 + a 15) ^ 2,
    4 * (a 2 + a 11) ^ 2, 4 * (a 2 - a 11) ^ 2, 4 * (a 1 + a 7) ^ 2, 4 * (a 1 - a 7) ^ 2,
    4 * (a 3 + a 5) ^ 2, 4 * (a 3 - a 5) ^ 2]

/-- The `[i]`-symmetry of a theta null point (Eq. (1), Lemma H.5(1)). -/
structure Sym (a : Fin 16 → F) : Prop where
  sym1 : a 1 = a 8
  sym2 : a 2 = a 4
  sym3 : a 3 = a 12
  sym5 : a 5 = a 10
  sym7 : a 7 = a 14
  sym11 : a 11 = a 13

/-- The six quadrics of Eq. (23) (Lemma H.5(2)): the Kummer variety of a Weil-type fourfold
lies in `V(F₁, …, F₆)`. -/
structure WeilQuadrics (a : Fin 16 → F) : Prop where
  F1 : -a 0 * a 6 + a 2 * a 4 - a 9 * a 15 + a 11 * a 13 = 0
  F2 : -a 1 * a 7 + a 3 * a 5 - a 8 * a 14 + a 10 * a 12 = 0
  F3 : -a 0 * a 15 + a 3 * a 12 + a 5 * a 10 - a 6 * a 9 = 0
  F4 : -a 1 * a 14 + a 2 * a 13 + a 4 * a 11 - a 7 * a 8 = 0
  F5 : -a 0 * a 9 + a 1 * a 8 - a 6 * a 15 + a 7 * a 14 = 0
  F6 : -a 2 * a 11 + a 3 * a 10 - a 4 * a 13 + a 5 * a 12 = 0

/-- Lemma H.5: both conditions at the theta null point. -/
structure NullRel (a : Fin 16 → F) : Prop extends Sym a, WeilQuadrics a

/-! ### Corollary G.3 and Lemma H.1: the `[i]`-adapted coordinates -/

/-- The change of theta coordinates of Corollary G.3, from the coordinates adapted to the MIKE
isogenies to those of an `[i]`-adapted symplectic basis (`y = adapted x`). -/
def adapted (a : Fin 16 → F) : Fin 16 → F :=
  ![a 0 + a 9 + a 6 + a 15, a 1 + a 8 + a 7 + a 14, a 2 + a 11 + a 4 + a 13,
    a 3 + a 10 + a 5 + a 12, a 0 - a 9 + a 6 - a 15, a 1 - a 8 + a 7 - a 14,
    a 2 - a 11 + a 4 - a 13, a 3 - a 10 + a 5 - a 12, a 0 + a 9 - a 6 - a 15,
    a 1 + a 8 - a 7 - a 14, a 2 + a 11 - a 4 - a 13, a 3 + a 10 - a 5 - a 12,
    a 0 - a 9 - a 6 + a 15, a 1 - a 8 - a 7 + a 14, a 2 - a 11 - a 4 + a 13,
    a 3 - a 10 - a 5 + a 12]

/-- The `[i]`-odd indices: the adapted coordinates vanishing at the null point
(Proposition G.3). -/
def oddList : List (Fin 16) := [5, 7, 10, 11, 13, 14]

/-- The labelling of Lemma H.1: `I_k = b_{ilab k}²`. -/
def ilab : Fin 10 → Fin 16 := ![0, 8, 4, 12, 2, 6, 1, 9, 3, 15]

/-- Left inverse of `ilab` on the `[i]`-even indices. -/
def ilabInv : Fin 16 → Fin 10 := ![0, 6, 4, 8, 2, 0, 5, 0, 1, 7, 0, 0, 3, 0, 0, 9]

theorem ilabInv_ilab (k : Fin 10) : ilabInv (ilab k) = k := by
  fin_cases k <;> rfl

theorem ilab_ilabInv {j : Fin 16} (hj : j ∉ oddList) : ilab (ilabInv j) = j := by
  fin_cases j <;> first | rfl | exact absurd (by decide) hj

/-- Proposition G.3: at an `[i]`-symmetric null point, the `[i]`-odd adapted coordinates
vanish. -/
theorem adapted_odd_eq_zero {a : Fin 16 → F} (h : Sym a) {j : Fin 16} (hj : j ∈ oddList) :
    adapted a j = 0 := by
  obtain ⟨s1, s2, s3, s5, s7, s11⟩ := h
  simp only [oddList, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [adapted, s1, s2, s3, s5, s7, s11]

/-- **Lemma H.1.** At an `[i]`-symmetric null point the MIKE invariants are the squares of the
`[i]`-even adapted coordinates: `I_MIKE = (b₀² : b₈² : b₄² : b₁₂² : b₂² : b₆² : b₁² : b₉² : b₃² : b₁₅²)`. -/
theorem IMIKE_eq_adapted_sq {a : Fin 16 → F} (h : Sym a) :
    IMIKE a = fun k => adapted a (ilab k) ^ 2 := by
  obtain ⟨s1, s2, s3, s5, s7, s11⟩ := h
  funext k
  fin_cases k <;> simp [IMIKE, adapted, ilab, ← s1, ← s2, ← s3, ← s5, ← s7, ← s11] <;> ring

/-! ### Definition H.1: the group `S_MIKE` -/

/-- `(4 5)(6 7)(8 9)`. -/
def g₁ : Equiv.Perm (Fin 10) := Equiv.swap 4 5 * Equiv.swap 6 7 * Equiv.swap 8 9

/-- `(1 7 9 8 4 2)(3 6 5)`. -/
def g₂ : Equiv.Perm (Fin 10) := [1, 7, 9, 8, 4, 2].formPerm * [3, 6, 5].formPerm

/-- `S_MIKE = ⟨g₁, g₂⟩`. (It has 72 elements: checked in `Test/Sanity.lean`.) -/
def SMIKE : Subgroup (Equiv.Perm (Fin 10)) := Subgroup.closure {g₁, g₂}

theorem g₁_zero : g₁ 0 = 0 := by decide
theorem g₂_zero : g₂ 0 = 0 := by decide

/-- `S_MIKE ⊂ S₉`: every element fixes `0`. -/
theorem SMIKE_fix_zero {σ : Equiv.Perm (Fin 10)} (hσ : σ ∈ SMIKE) : σ 0 = 0 := by
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact g₁_zero
    · exact g₂_zero
  | one => rfl
  | mul x y _ _ hx hy => simp [Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx => rw [Equiv.Perm.inv_eq_iff_eq, hx]

/-- The action `(x₀ : … : x₉) ↦ (x₀ : x_{σ(1)} : … : x_{σ(9)})` of Theorem 4.2. -/
def act (σ : Equiv.Perm (Fin 10)) (x : Fin 10 → F) : Fin 10 → F := fun i => x (σ i)

/-! ### Definition 4.3 and Lemma H.4 -/

/-- `J_k = Σ_{i=1}^{9} I_i^k`. -/
def J (I : Fin 10 → F) (k : ℕ) : F := ∑ i ∈ univ.erase (0 : Fin 10), I i ^ k

/-- `J_MIKE = (J₁ : … : J₅) ∈ P(1,2,3,4,5)`, as the vector `(J₁, …, J₅)`. -/
def JMIKE (I : Fin 10 → F) : Fin 5 → F := fun k => J I (k.val + 1)

theorem J_eq (I : Fin 10 → F) (k : ℕ) : J I k = (∑ i, I i ^ k) - I 0 ^ k := by
  rw [J, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 10))]; ring

/-- `J_k` is invariant under every permutation of `I₁, …, I₉`. -/
theorem J_act {σ : Equiv.Perm (Fin 10)} (h0 : σ 0 = 0) (I : Fin 10 → F) (k : ℕ) :
    J (act σ I) k = J I k := by
  rw [J_eq, J_eq]
  simp only [act, h0]
  rw [Equiv.sum_comp σ (fun i => I i ^ k)]

/-- `J_k` is homogeneous of degree `k`. -/
theorem J_smul (u : F) (I : Fin 10 → F) (k : ℕ) : J (fun i => u * I i) k = u ^ k * J I k := by
  simp only [J, mul_pow, Finset.mul_sum]

/-- Equality in the weighted projective space `P(1,2,3,4,5)`. -/
def WEquiv (x y : Fin 5 → F) : Prop := ∃ u : Fˣ, ∀ k : Fin 5, y k = (u : F) ^ (k.val + 1) * x k

/-- **Lemma H.4.** If `I = u · σ(I')` for some `σ ∈ S_MIKE` and unit `u` (as Theorem 4.2
gives for isomorphic `X ≅ X'`), then `J_MIKE(I) = J_MIKE(I')` in `P(1,2,3,4,5)`. -/
theorem JMIKE_congr {I I' : Fin 10 → F} {σ : Equiv.Perm (Fin 10)} (hσ : σ ∈ SMIKE) (u : Fˣ)
    (h : I = fun i => (u : F) * act σ I' i) : WEquiv (JMIKE I') (JMIKE I) :=
  ⟨u, fun k => by
    simp only [JMIKE, h, J_smul, J_act (SMIKE_fix_zero hσ)]⟩

end CommRing

/-! ### Algorithm 3 -/

section Field
variable [Field F]

/-- Algorithm 3: `(3, Σ I_{i,n}², …, Σ I_{i,n}⁵)` with `I_{i,n} = I_i / I₀`. -/
def alg3 (I : Fin 10 → F) : Fin 5 → F :=
  fun k => if k = 0 then 3 else ∑ i ∈ Finset.univ.erase (0 : Fin 10), (I i / I 0) ^ (k.val + 1)

/-- Algorithm 3 returns `J_MIKE(X)` rescaled by `I₀⁻¹` in `P(1,2,3,4,5)` — exactly, provided
`I₀ ≠ 0` and `J₁ = 3 I₀` (the normalisation "J₁/3 = I₀" of §4.3). -/
theorem alg3_eq {I : Fin 10 → F} (h0 : I 0 ≠ 0) (hJ1 : J I 1 = 3 * I 0) (k : Fin 5) :
    alg3 I k = (I 0)⁻¹ ^ (k.val + 1) * JMIKE I k := by
  by_cases hk : k = 0
  · subst hk
    have : alg3 I 0 = 3 := by simp [alg3]
    rw [this]
    simp only [JMIKE, Fin.val_zero, zero_add, pow_one, hJ1]
    field_simp
  · simp only [alg3, hk, ↓reduceIte, JMIKE, J, Finset.mul_sum, div_eq_mul_inv, mul_pow, mul_comm]

/-- Hence `alg3 I` and `J_MIKE(I)` are the same point of `P(1,2,3,4,5)`. -/
theorem alg3_wequiv {I : Fin 10 → F} (h0 : I 0 ≠ 0) (hJ1 : J I 1 = 3 * I 0) :
    WEquiv (JMIKE I) (alg3 I) :=
  ⟨Units.mk0 _ (inv_ne_zero h0), fun k => by rw [alg3_eq h0 hJ1]; rfl⟩

end Field

end MikeVerification.Math.Invariants
