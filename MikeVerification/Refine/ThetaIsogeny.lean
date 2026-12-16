import MikeVerification.Refine.Theta
import MikeVerification.Refine.Invariants

/-!
# Refinement: algebraic consistency of the theta isogeny and doubling formulas

What the level-2 theta formulas of `Impl.Theta` *mean* (that `isogenyEval` is a 2-isogeny of
abelian fourfolds, that `double` is multiplication by 2) needs the theory of theta functions,
which Mathlib does not have. This file proves the algebraic statements about them that do not:

* **Lemma H.5 is self-dual** (`nullRel_had`, `weilQuadrics_had_iff`): on `[i]`-symmetric
  points the Hadamard transform maps the quadrics `F₁, …, F₆` of Eq. (23) to linear
  combinations of themselves. So a codomain null point `θ(0) = H(θ̃(0))` satisfies Lemma H.5 if
  and only if its dual null point `θ̃(0)` does (`weilQuadrics_ofInvDual`): the hypothesis
  `MikeModel.weilQuadrics` is a statement about the *output of Algorithm 4*, before the final
  Hadamard transform.
* **The formulas are `[i]`-equivariant** (`had_tauAct`, `isogenyEval_tauAct`,
  `double_tauAct`): the 2-isogeny and the doubling commute with the action `τ` of `[i]` on
  theta coordinates, hence map `[i]`-symmetric points to `[i]`-symmetric points.
* **`[2] 0 = 0`** (`double_null`): doubling fixes the theta null point, projectively.
* **Doubling is two 2-isogeny steps** (`double_eq_isogeny_comp`): for a dual null point `D` of
  the canonical 2-isogeny `f` (`D² = H(θ(0)²)`), `[2] = f̂ ∘ f`, where `f` is `isogenyEval`
  with inverse dual null point `D⁻¹` and `f̂` is `isogenyEval` with inverse dual null point
  `θ(0)⁻¹`, read in dual coordinates.
-/

set_option linter.unusedSectionVars false

namespace MikeVerification.Refine.ThetaIsogeny
open Impl.Theta Math.Invariants Refine.Theta

variable {F : Type*} [CommRing F]

/-- A theta point as a function on `Z₂⁴`. `Refine.Invariants.nullFn S = fn S.null`. -/
def fn (P : P4 F) : Fin 16 → F := fun i => P[i]

/-! ### Lemma H.5 is stable under the Hadamard transform -/

/-- The quadrics of Eq. (23) on a decompressed point, in the ten coordinates. -/
theorem weilQuadrics_decompress (z : C4 F) : WeilQuadrics (fn (C4.decompress z)) ↔
    (-z[0] * z[5] + z[2] * z[2] - z[7] * z[9] + z[8] * z[8] = 0 ∧
     -z[1] * z[6] + z[3] * z[4] - z[1] * z[6] + z[4] * z[3] = 0 ∧
     -z[0] * z[9] + z[3] * z[3] + z[4] * z[4] - z[5] * z[7] = 0 ∧
     -z[1] * z[6] + z[2] * z[8] + z[2] * z[8] - z[6] * z[1] = 0 ∧
     -z[0] * z[7] + z[1] * z[1] - z[5] * z[9] + z[6] * z[6] = 0 ∧
     -z[2] * z[8] + z[3] * z[4] - z[2] * z[8] + z[4] * z[3] = 0) := by
  constructor
  · rintro ⟨F1, F2, F3, F4, F5, F6⟩
    exact ⟨F1, F2, F3, F4, F5, F6⟩
  · rintro ⟨F1, F2, F3, F4, F5, F6⟩
    exact ⟨F1, F2, F3, F4, F5, F6⟩

/-- On decompressed points, the Hadamard transform maps the quadrics `F₁, …, F₆` to linear
combinations of themselves: `F₁ ∘ H = 8 (F₁ + F₂ + F₃ + F₄)`, `F₂ ∘ H = 8 (F₁ - F₃ + F₆)`, … -/
theorem weilQuadrics_had_decompress (z : C4 F) (h : WeilQuadrics (fn (C4.decompress z))) :
    WeilQuadrics (fn (P4.had (C4.decompress z))) := by
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := (weilQuadrics_decompress z).mp h
  rw [← C4.decompress_had, weilQuadrics_decompress]
  simp only [C4.had_get0, C4.had_get1, C4.had_get2, C4.had_get3, C4.had_get4, C4.had_get5,
    C4.had_get6, C4.had_get7, C4.had_get8, C4.had_get9]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination 8 * F1 + 8 * F2 + 8 * F3 + 8 * F4
  · linear_combination 8 * F1 - 8 * F3 + 8 * F6
  · linear_combination 8 * F1 + 8 * F5 - 8 * F2 - 8 * F6
  · linear_combination 8 * F1 - 8 * F5 - 8 * F4
  · linear_combination 8 * F3 + 8 * F5 - 8 * F4 + 8 * F6
  · linear_combination 8 * F5 - 8 * F3 + 8 * F2

/-- The Hadamard transform preserves `[i]`-symmetry. -/
theorem isSym_had {P : P4 F} (h : IsSym P) : IsSym P.had := by
  rw [← C4.decompress_compress h]; exact C4.had_isSym _

/-- **Lemma H.5(2) is stable under the Hadamard transform**: if an `[i]`-symmetric point
satisfies the quadrics `F₁, …, F₆`, so does its Hadamard transform. -/
theorem weilQuadrics_had {P : P4 F} (hs : IsSym P) (hq : WeilQuadrics (fn P)) :
    WeilQuadrics (fn P.had) := by
  rw [← C4.decompress_compress hs] at hq ⊢
  exact weilQuadrics_had_decompress _ hq

/-- Rescaling by a nonzero scalar does not affect the quadrics. -/
theorem weilQuadrics_of_smul {K : Type*} [Field K] {a : Fin 16 → K} {c : K} (hc : c ≠ 0)
    (h : WeilQuadrics (fun i => c * a i)) : WeilQuadrics a := by
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := h
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor <;> apply mul_left_cancel₀ hc2
  · linear_combination F1
  · linear_combination F2
  · linear_combination F3
  · linear_combination F4
  · linear_combination F5
  · linear_combination F6

/-- **Lemma H.5(2) is self-dual.** In characteristic `≠ 2`, an `[i]`-symmetric point satisfies
the quadrics `F₁, …, F₆` if and only if its Hadamard transform does. -/
theorem weilQuadrics_had_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {P : P4 K}
    (hs : IsSym P) : WeilQuadrics (fn P.had) ↔ WeilQuadrics (fn P) := by
  refine ⟨fun h => ?_, weilQuadrics_had hs⟩
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  have := weilQuadrics_had (isSym_had hs) h
  rw [P4.had_had] at this
  have hfn : fn (P.map (16 * ·)) = fun i => 16 * fn P i := by funext i; simp [fn]
  rw [hfn] at this
  exact weilQuadrics_of_smul h16 this

/-- **The codomain of a 2-isogeny satisfies Lemma H.5 as soon as its dual null point does.**
`Struct4.ofInvDual I` is the theta structure with null point `θ(0) = H(θ̃(0))`, where
`θ̃(0) = I^{⊙-1}` is the inverse of the output `I` of Algorithm 4 (`weilCodomain`). -/
theorem weilQuadrics_ofInvDual (I : P4 F)
    (h : WeilQuadrics (fn (C4.decompress I.compress.pseudoInv))) :
    WeilQuadrics (fn (Struct4.ofInvDual I).null) := by
  show WeilQuadrics (fn (C4.decompress (C4.had I.compress.pseudoInv)))
  rw [C4.decompress_had]
  exact weilQuadrics_had_decompress _ h

/-- Lemma H.5, both parts, for the codomain computed by `isogenyCodomain` (one step of the
dimension-4 chain), from the quadrics at its dual null point. -/
theorem nullRel_isogenyCodomain {K : Type*} [Field K] (K₁ K₂ : P4 K)
    (h : WeilQuadrics (fn (C4.decompress
      (weilCodomain K₁.sq.had K₂.sq.had).compress.pseudoInv))) :
    NullRel (Refine.Invariants.nullFn (isogenyCodomain K₁ K₂).1) :=
  { toSym := Refine.Invariants.isSym_sym (ofInvDual_isSym _)
    toWeilQuadrics := weilQuadrics_ofInvDual _ h }

/-! ### `[i]`-equivariance -/

/-- The action of `[i]` on theta coordinates: `(τ · P)_j = P_{τ(j)}`, `τ` the reversal of the
four index bits (§4.3, Eq. (1)). `IsSym P` says `τ · P = P`. -/
def tauAct (P : P4 F) : P4 F :=
  #v[P[0], P[8], P[4], P[12], P[2], P[10], P[6], P[14], P[1], P[9], P[5], P[13], P[3], P[11], P[7], P[15]]

theorem tauAct_get0 (P : P4 F) : (tauAct P)[0] = P[0] := rfl
theorem tauAct_get1 (P : P4 F) : (tauAct P)[1] = P[8] := rfl
theorem tauAct_get2 (P : P4 F) : (tauAct P)[2] = P[4] := rfl
theorem tauAct_get3 (P : P4 F) : (tauAct P)[3] = P[12] := rfl
theorem tauAct_get4 (P : P4 F) : (tauAct P)[4] = P[2] := rfl
theorem tauAct_get5 (P : P4 F) : (tauAct P)[5] = P[10] := rfl
theorem tauAct_get6 (P : P4 F) : (tauAct P)[6] = P[6] := rfl
theorem tauAct_get7 (P : P4 F) : (tauAct P)[7] = P[14] := rfl
theorem tauAct_get8 (P : P4 F) : (tauAct P)[8] = P[1] := rfl
theorem tauAct_get9 (P : P4 F) : (tauAct P)[9] = P[9] := rfl
theorem tauAct_get10 (P : P4 F) : (tauAct P)[10] = P[5] := rfl
theorem tauAct_get11 (P : P4 F) : (tauAct P)[11] = P[13] := rfl
theorem tauAct_get12 (P : P4 F) : (tauAct P)[12] = P[3] := rfl
theorem tauAct_get13 (P : P4 F) : (tauAct P)[13] = P[11] := rfl
theorem tauAct_get14 (P : P4 F) : (tauAct P)[14] = P[7] := rfl
theorem tauAct_get15 (P : P4 F) : (tauAct P)[15] = P[15] := rfl

theorem isSym_iff_tauAct {P : P4 F} : IsSym P ↔ tauAct P = P := by
  constructor
  · intro h
    ext i hi
    interval_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 5
    · exact h 6
    · exact h 7
    · exact h 8
    · exact h 9
    · exact h 10
    · exact h 11
    · exact h 12
    · exact h 13
    · exact h 14
    · exact h 15
  · intro h j
    fin_cases j
    · show (tauAct P)[0] = P[0]; rw [h]
    · show (tauAct P)[1] = P[1]; rw [h]
    · show (tauAct P)[2] = P[2]; rw [h]
    · show (tauAct P)[3] = P[3]; rw [h]
    · show (tauAct P)[4] = P[4]; rw [h]
    · show (tauAct P)[5] = P[5]; rw [h]
    · show (tauAct P)[6] = P[6]; rw [h]
    · show (tauAct P)[7] = P[7]; rw [h]
    · show (tauAct P)[8] = P[8]; rw [h]
    · show (tauAct P)[9] = P[9]; rw [h]
    · show (tauAct P)[10] = P[10]; rw [h]
    · show (tauAct P)[11] = P[11]; rw [h]
    · show (tauAct P)[12] = P[12]; rw [h]
    · show (tauAct P)[13] = P[13]; rw [h]
    · show (tauAct P)[14] = P[14]; rw [h]
    · show (tauAct P)[15] = P[15]; rw [h]

theorem tauAct_sq (P : P4 F) : (tauAct P).sq = tauAct P.sq := by
  ext i hi; interval_cases i <;> simp [tauAct, P4.sq]

theorem tauAct_mul (P Q : P4 F) : (tauAct P).mul (tauAct Q) = tauAct (P.mul Q) := by
  ext i hi; interval_cases i <;> simp [tauAct, P4.mul]

/-- The Hadamard transform commutes with `[i]`: `τ` is an orthogonal change of basis of `Z₂⁴`. -/
theorem had_tauAct (P : P4 F) : (tauAct P).had = tauAct P.had := by
  ext i hi
  interval_cases i <;>
    simp only [P4.had_get0, P4.had_get1, P4.had_get2, P4.had_get3, P4.had_get4, P4.had_get5, P4.had_get6, P4.had_get7, P4.had_get8, P4.had_get9, P4.had_get10, P4.had_get11, P4.had_get12, P4.had_get13, P4.had_get14, P4.had_get15,
      tauAct_get0, tauAct_get1, tauAct_get2, tauAct_get3, tauAct_get4, tauAct_get5, tauAct_get6, tauAct_get7, tauAct_get8, tauAct_get9, tauAct_get10, tauAct_get11, tauAct_get12, tauAct_get13, tauAct_get14, tauAct_get15] <;>
    ring

/-- **The 2-isogeny formula is `[i]`-equivariant**: for an `[i]`-symmetric inverse dual null
point, `f(τ · P) = τ · f(P)`. -/
theorem isogenyEval_tauAct {I : P4 F} (hI : IsSym I) (P : P4 F) :
    isogenyEval I (tauAct P) = tauAct (isogenyEval I P) := by
  have hI' := isSym_iff_tauAct.mp hI
  simp only [isogenyEval]
  rw [tauAct_sq, had_tauAct]
  conv_lhs => rw [← hI']
  rw [tauAct_mul, had_tauAct]

/-- A 2-isogeny maps `[i]`-symmetric points to `[i]`-symmetric points. -/
theorem isSym_isogenyEval {I P : P4 F} (hI : IsSym I) (hP : IsSym P) :
    IsSym (isogenyEval I P) := by
  rw [isSym_iff_tauAct] at hP ⊢
  rw [← isogenyEval_tauAct hI, hP]

/-- **Doubling is `[i]`-equivariant**: `[2](τ · P) = τ · [2]P`, for a theta structure with
`[i]`-symmetric constants (such as those built by `ofNull` and `ofInvDual`). -/
theorem double_tauAct {S : Struct4 F} (h1 : IsSym S.invNull) (h2 : IsSym S.invDualSq)
    (P : P4 F) : S.double (tauAct P) = tauAct (S.double P) := by
  have h1' := isSym_iff_tauAct.mp h1
  have h2' := isSym_iff_tauAct.mp h2
  simp only [Struct4.double]
  rw [tauAct_sq, had_tauAct, tauAct_sq]
  conv_lhs => rw [← h1', ← h2']
  rw [tauAct_mul, had_tauAct, tauAct_mul]

theorem ofNull_invNull_isSym (O : P4 F) : IsSym (Struct4.ofNull O).invNull :=
  C4.decompress_isSym _
theorem ofNull_invDualSq_isSym (O : P4 F) : IsSym (Struct4.ofNull O).invDualSq :=
  C4.decompress_isSym _
theorem ofInvDual_invNull_isSym (I : P4 F) : IsSym (Struct4.ofInvDual I).invNull :=
  C4.decompress_isSym _
theorem ofInvDual_invDualSq_isSym (I : P4 F) : IsSym (Struct4.ofInvDual I).invDualSq :=
  C4.decompress_isSym _

/-- Doubling maps `[i]`-symmetric points to `[i]`-symmetric points. -/
theorem isSym_double {S : Struct4 F} (h1 : IsSym S.invNull) (h2 : IsSym S.invDualSq)
    {P : P4 F} (hP : IsSym P) : IsSym (S.double P) := by
  rw [isSym_iff_tauAct] at hP ⊢
  rw [← double_tauAct h1 h2, hP]

/-! ### Doubling -/

theorem sq_get (P : P4 F) (i : ℕ) (hi : i < 16) : (P.sq)[i] = P[i] * P[i] := by simp [P4.sq]

theorem mul_get (P Q : P4 F) (i : ℕ) (hi : i < 16) : (P.mul Q)[i] = P[i] * Q[i] := by
  simp [P4.mul]

/-- The Hadamard transform is linear. -/
theorem had_smul (c : F) (P : P4 F) : P4.had (P.map (c * ·)) = (P4.had P).map (c * ·) := by
  ext i hi
  interval_cases i <;>
    simp only [P4.had_get0, P4.had_get1, P4.had_get2, P4.had_get3, P4.had_get4, P4.had_get5, P4.had_get6, P4.had_get7, P4.had_get8, P4.had_get9, P4.had_get10, P4.had_get11, P4.had_get12, P4.had_get13, P4.had_get14, P4.had_get15, Vector.getElem_map] <;>
    ring

theorem sq_smul (c : F) (P : P4 F) : P4.sq (P.map (c * ·)) = (P4.sq P).map (c * c * ·) := by
  ext i hi; simp only [sq_get, Vector.getElem_map]; ring

theorem smul_mul (c : F) (P Q : P4 F) :
    P4.mul (P.map (c * ·)) Q = (P4.mul P Q).map (c * ·) := by
  ext i hi; simp only [mul_get, Vector.getElem_map]; ring

theorem sq_mul (P Q : P4 F) : (P.mul Q).sq = P.sq.mul Q.sq := by
  ext i hi; simp only [mul_get, sq_get]; ring

/-- The pseudo-inverse commutes with squaring. -/
theorem pseudoInv_sq (z : C4 F) : (C4.pseudoInv z).sq = C4.pseudoInv z.sq := by
  ext i hi
  interval_cases i <;>
    simp [C4.pseudoInv, C4.sq, List.finRange, List.ofFn, Fin.foldr_succ, List.filter] <;> ring

/-- `decompress (pseudoInv w)` is a projective inverse of `decompress w`. -/
theorem decompress_mul_pseudoInv (w : C4 F) (i : ℕ) (hi : i < 16) :
    (C4.decompress w)[i] * (C4.decompress (C4.pseudoInv w))[i] = ∏ j : Fin 10, w[j] := by
  interval_cases i <;> simp only [C4.decompress_get0, C4.decompress_get1, C4.decompress_get2, C4.decompress_get3, C4.decompress_get4, C4.decompress_get5, C4.decompress_get6, C4.decompress_get7, C4.decompress_get8, C4.decompress_get9, C4.decompress_get10, C4.decompress_get11, C4.decompress_get12, C4.decompress_get13, C4.decompress_get14, C4.decompress_get15]
  · exact C4.mul_pseudoInv w 0
  · exact C4.mul_pseudoInv w 1
  · exact C4.mul_pseudoInv w 2
  · exact C4.mul_pseudoInv w 3
  · exact C4.mul_pseudoInv w 2
  · exact C4.mul_pseudoInv w 4
  · exact C4.mul_pseudoInv w 5
  · exact C4.mul_pseudoInv w 6
  · exact C4.mul_pseudoInv w 1
  · exact C4.mul_pseudoInv w 7
  · exact C4.mul_pseudoInv w 4
  · exact C4.mul_pseudoInv w 8
  · exact C4.mul_pseudoInv w 3
  · exact C4.mul_pseudoInv w 8
  · exact C4.mul_pseudoInv w 6
  · exact C4.mul_pseudoInv w 9

/-- **`[2] 0 = 0`.** Doubling fixes the theta null point, up to the explicit projective factor
`16 · ∏ H(θ(0)²)ⱼ · ∏ θ(0)ⱼ` (products over the ten independent coordinates). -/
theorem double_null {O : P4 F} (hO : IsSym O) :
    (Struct4.ofNull O).double O =
      O.map ((16 * (∏ j : Fin 10, (O.compress.sq.had)[j]) * ∏ j : Fin 10, (O.compress)[j]) * ·) := by
  obtain ⟨z, rfl⟩ : ∃ z, O = C4.decompress z := ⟨_, (C4.decompress_compress hO).symm⟩
  simp only [Struct4.ofNull, Struct4.double, C4.compress_decompress]
  -- `H(θ(0)²)² ⊙ H(θ(0)²)⁻¹ = (∏ …) · H(θ(0)²)`
  have h1 : (C4.decompress z).sq.had.sq.mul (C4.decompress (C4.pseudoInv z.sq.had)) =
      ((C4.decompress z.sq).had).map ((∏ j : Fin 10, (z.sq.had)[j]) * ·) := by
    rw [← C4.decompress_sq, ← C4.decompress_had]
    ext i hi
    rw [mul_get, sq_get, Vector.getElem_map, mul_assoc, decompress_mul_pseudoInv]
    ring
  rw [h1, had_smul, P4.had_had]
  ext i hi
  rw [mul_get, Vector.getElem_map, Vector.getElem_map, Vector.getElem_map, C4.decompress_sq,
    sq_get]
  have := decompress_mul_pseudoInv z i hi
  linear_combination (16 * (∏ j : Fin 10, (z.sq.had)[j]) * (C4.decompress z)[i]) * this

/-- **Doubling is the composition of two 2-isogeny steps** ([Dar25b, Alg. 5.2]). Let `D` be a
dual null point of the canonical 2-isogeny `f` out of the theta structure `ofNull O`, i.e.
`D² = H(θ(0)²)`. Then `f = isogenyEval D⁻¹`, its dual `f̂` is `isogenyEval θ(0)⁻¹` applied in
dual coordinates, and `f̂ ∘ f = [2]` (read in dual coordinates, up to the factor `2⁸`):

  `isogenyEval θ(0)⁻¹ (H (isogenyEval D⁻¹ P)) = 2⁸ · H ([2] P)`. -/
theorem double_eq_isogeny_comp (O : P4 F) {D : C4 F} (hD : D.sq = O.compress.sq.had)
    (P : P4 F) :
    isogenyEval (Struct4.ofNull O).invNull
        (P4.had (isogenyEval (C4.decompress D.pseudoInv) P)) =
      (P4.had ((Struct4.ofNull O).double P)).map (256 * ·) := by
  have hI : (C4.decompress D.pseudoInv).sq = (Struct4.ofNull O).invDualSq := by
    show _ = C4.decompress (C4.pseudoInv O.compress.sq.had)
    rw [← hD, ← pseudoInv_sq, C4.decompress_sq]
  simp only [isogenyEval, Struct4.double]
  rw [P4.had_had, sq_smul, sq_mul, hI, had_smul, smul_mul, had_smul]
  ext i hi
  simp only [Vector.getElem_map]; ring

end MikeVerification.Refine.ThetaIsogeny
