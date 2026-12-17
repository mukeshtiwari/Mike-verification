import MikeVerification.Impl.Theta
import MikeVerification.Math.Invariants
import MikeVerification.Refine.Theta
import Mathlib.Algebra.BigOperators.Fin

/-!
# Refinement: the executable invariants are the MIKE invariants

`Impl.Theta.specialModuli` follows `mike_py` and does **not** evaluate the ten quadrics of
Definition 4.2 directly: it computes `I₀, …, I₃` and recovers `I₄, …, I₉` from them and
`16 a₃ a₅` through the relations of Lemma H.5. We prove (`specialModuli_eq`) that on any theta
null point satisfying Lemma H.5 (`NullRel`) this gives exactly

  `specialModuli = (2 I₁ / I₀, …, 2 I₉ / I₀)`,

so `absoluteInvariants = (λ² J₂, λ³ J₃, λ⁴ J₄, λ⁵ J₅)` with `λ = 2 / I₀` (`absoluteInvariants_eq`):
the hashed value is the point `J_MIKE(X) ∈ P(1,2,3,4,5)` normalised by `J₁ ↦ 2 J₁ / I₀` (`= 6`
when `J₁ = 3 I₀`). Consequently (`absoluteInvariants_congr`) two parties whose codomains have
theta null points related as in the conclusion of Theorem 4.2 hash the same value. Only the
rescaling of `I₀` and of the power sums `J₂, …, J₅` matters (`absoluteInvariants_congr_of_J`),
which is what the correctness theorem uses.
-/

namespace MikeVerification.Refine.Invariants
open Impl.Theta Math.Invariants

variable {F : Type*} [Field F]

/-- The theta null point of a dimension-4 theta structure, as a function on `Z₂⁴`. -/
def nullFn (S : Struct4 F) : Fin 16 → F := fun i => S.null[i]

set_option linter.unusedSectionVars false in
/-- The executable `[i]`-symmetry (`Refine.Theta.IsSym`) is Lemma H.5(1). -/
theorem isSym_sym {S : Struct4 F} (h : Refine.Theta.IsSym S.null) : Sym (nullFn S) := by
  have h8 := h 8; have h4 := h 4; have h12 := h 12; have h10 := h 10; have h14 := h 14
  have h13 := h 13
  simp only [Refine.Theta.tau] at h8 h4 h12 h10 h14 h13
  norm_num at h8 h4 h12 h10 h14 h13
  exact ⟨h8, h4, h12, h10, h14, h13⟩

theorem key {A C B D : F} (h1 : A = C) (h2 : B = D) : A * B⁻¹ = C * D⁻¹ := by rw [h1, h2]

/-- **The executable special moduli are `2 I_k / I₀`.** -/
theorem specialModuli_eq (S : Struct4 F) (h : NullRel (nullFn S)) :
    let I := IMIKE (nullFn S)
    specialModuli S = #v[2 * I 1 * (I 0)⁻¹, 2 * I 2 * (I 0)⁻¹, 2 * I 3 * (I 0)⁻¹,
      2 * I 4 * (I 0)⁻¹, 2 * I 5 * (I 0)⁻¹, 2 * I 6 * (I 0)⁻¹, 2 * I 7 * (I 0)⁻¹,
      2 * I 8 * (I 0)⁻¹, 2 * I 9 * (I 0)⁻¹] := by
  obtain ⟨⟨s1, s2, s3, s5, s7, s11⟩, ⟨F1, -, F3, F4, F5, F6⟩⟩ := h
  simp only [nullFn, Fin.getElem_fin, Fin.isValue] at s1 s2 s3 s5 s7 s11 F1 F3 F4 F5 F6
  norm_num at s1 s2 s3 s5 s7 s11 F1 F3 F4 F5 F6
  rw [← s2] at F1 F4 F6
  rw [← s11] at F1 F4 F6
  rw [← s1, ← s7] at F4 F5
  rw [← s3, ← s5] at F3 F6
  simp only [specialModuli, IMIKE, nullFn, Fin.getElem_fin]
  simp only [Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  simp only [Vector.mk.injEq, Array.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc]; exact key (by ring) (by ring)
  · rw [← mul_assoc]; exact key (by ring) (by ring)
  · rw [← mul_assoc]; exact key (by ring) (by ring)
  · exact key (by linear_combination -8 * F1 + 8 * F6) (by ring)
  · exact key (by linear_combination -8 * F1 - 8 * F6) (by ring)
  · exact key (by linear_combination -8 * F5 + 8 * F4 + 8 * F6) (by ring)
  · exact key (by linear_combination -8 * F5 - 8 * F4 - 8 * F6) (by ring)
  · exact key (by linear_combination -8 * F3) (by ring)
  · exact key (by linear_combination -8 * F3) (by ring)

/-- **The executable absolute invariants are `J_MIKE` normalised by `λ = 2 / I₀`.** -/
theorem absoluteInvariants_eq (S : Struct4 F) (h : NullRel (nullFn S)) {I : Fin 10 → F}
    (hI : I = IMIKE (nullFn S)) :
    absoluteInvariants S = ((2 * (I 0)⁻¹) ^ 2 * J I 2, (2 * (I 0)⁻¹) ^ 3 * J I 3,
      (2 * (I 0)⁻¹) ^ 4 * J I 4, (2 * (I 0)⁻¹) ^ 5 * J I 5) := by
  have hm := specialModuli_eq S h
  simp only [← hI] at hm
  simp only [absoluteInvariants, hm, J_eq, Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Vector.toList_mk, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Prod.mk.injEq]
  simp only [Fin.sum_univ_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- **Hashed invariants are an isomorphism invariant.** If the theta null points of two codomains
satisfy Lemma H.5 and their MIKE invariants are related as in the conclusion of Theorem 4.2
(`I = u · σ(I')`, `σ ∈ S_MIKE`), the executable `absoluteInvariants` agree exactly. -/
theorem absoluteInvariants_congr {S S' : Struct4 F} (h : NullRel (nullFn S))
    (h' : NullRel (nullFn S')) {σ : Equiv.Perm (Fin 10)} (hσ : σ ∈ SMIKE) (u : Fˣ)
    (hI : IMIKE (nullFn S) = fun i => (u : F) * act σ (IMIKE (nullFn S')) i) :
    absoluteInvariants S = absoluteInvariants S' := by
  rw [absoluteInvariants_eq S h hI.symm, absoluteInvariants_eq S' h' rfl]
  have h0 := SMIKE_fix_zero hσ
  have hu : (u : F) ≠ 0 := u.ne_zero
  have hJ (k : ℕ) := J_act h0 (IMIKE (nullFn S')) k
  unfold act at hJ
  simp only [J_smul, act, h0, mul_inv, Prod.mk.injEq, hJ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- **Hashed invariants are an isomorphism invariant, from the power sums alone.** If the theta
null points of two codomains satisfy Lemma H.5 and `I₀ = c I₀'`, `J_n = cⁿ J_n'` (`n ≥ 1`) for a
nonzero `c` (as `Math.Invariants.imike_of_thetaChange` gives), the executable
`absoluteInvariants` agree exactly. Neither `I₀` nor any other invariant needs to be nonzero. -/
theorem absoluteInvariants_congr_of_J {S S' : Struct4 F} (h : NullRel (nullFn S))
    (h' : NullRel (nullFn S')) {c : F} (hc : c ≠ 0)
    (h0 : IMIKE (nullFn S) 0 = c * IMIKE (nullFn S') 0)
    (hJ : ∀ n, n ≠ 0 → J (IMIKE (nullFn S)) n = c ^ n * J (IMIKE (nullFn S')) n) :
    absoluteInvariants S = absoluteInvariants S' := by
  rw [absoluteInvariants_eq S h rfl, absoluteInvariants_eq S' h' rfl, hJ 2 (by norm_num),
    hJ 3 (by norm_num), hJ 4 (by norm_num), hJ 5 (by norm_num), h0]
  have key (k : ℕ) (x y : F) : (2 * (c * x)⁻¹) ^ k * (c ^ k * y) = (2 * x⁻¹) ^ k * y := by
    rw [mul_inv]
    calc _ = (2 * x⁻¹) ^ k * (c⁻¹ * c) ^ k * y := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc, one_pow, mul_one]
  simp only [key]

end MikeVerification.Refine.Invariants
