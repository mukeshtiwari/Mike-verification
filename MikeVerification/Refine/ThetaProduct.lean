import MikeVerification.Refine.WeilCodomain
import MikeVerification.Refine.ThetaIsogeny
import MikeVerification.Math.Theta1
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# Refinement: the dimension-4 theta formulas on products of elliptic curves

`Impl.Theta` implements level-2 theta arithmetic on abelian fourfolds: doubling
(`Struct4.double`) and the evaluation of a 2-isogeny (`isogenyEval`). What these formulas compute
on a general fourfold cannot be stated in Mathlib, which has no abelian varieties of dimension
greater than 1. On a *product* of four elliptic curves it can. The product theta structure has
null point `θ_i = ∏ₖ θ⁽ᵏ⁾(0)_{iₖ}`, where `iₖ` is bit `k` of the index `i` (`prod4`). The
dimension-1 theory of `Math.Theta1` relates `θ⁽ᵏ⁾` to Mathlib's elliptic curves.

* `had_prod4`: the Hadamard transform of a product point is the product of the
  dimension-1 transforms (and so are coordinatewise squares, products and inverses).
* `double_prod4` (**doubling**): for a product null point that is `[i]`-symmetric (curves
  `E₁ × E₂ × E₂ × E₁`, which is what the bit reversal of §4.3 requires) with nonzero
  coordinates, `Struct4.double` on a product point is a nonzero multiple of the product of the
  dimension-1 doublings. With `Math.Theta1.double_rep` (`double_prod4_rep`), it computes
  `([2]P₁, [2]P₂, [2]P₃, [2]P₄)` in Mathlib's groups.
* `isogenyEval_prod4` (**2-isogenies**): with the inverse dual null point of a product
  codomain, `isogenyEval` on a product point is the product of the dimension-1 evaluations.
  With `Math.Theta1.iso_rep` (`isogenyEval_prod4_rep`), it computes
  `(ψ₁ P₁, ψ₂ P₂, ψ₃ P₃, ψ₄ P₄)` for the theta 2-isogenies `ψₖ = Theta1.iso`, which are group
  homomorphisms with kernel `{0, (αₖ, 0)}`.

* `weilCodomain_sim`, `isogenyCodomain_prod` (**codomain**): Algorithm 4, fed with product
  points satisfying the kernel condition in factors 2 and 3, returns the product inverse dual
  null point, and `Struct4.ofInvDual` a theta structure of the product of the codomain curves.
  With `ProdStruct.double_rep4` and `Rep4.isogenyEval`, a whole step of the dimension-4 chain
  (codomain, evaluation, doubling on the codomain) is verified on products, and steps compose.
* `weilQuadrics_prod4`: the quadrics of Lemma H.5(2) hold at symmetric product null points.

* `kernel_cond_factor`: the kernel condition of `isogenyCodomain_prod` says that the consumed
  points are 8-torsion points above the kernel (`Math.Theta1.kernel_cond`; the converse is
  `Theta1.cond_of_two_nsmul`).

The whole chain on products is in `Refine/ThetaChainProduct.lean`. Not covered: the
dimension-2 formulas of the gluing (`Struct2`, `twoIsogeny`), and anything about fourfolds that
are not products, which is where MIKE's chain lives after the gluing.
-/

namespace MikeVerification.Refine.ThetaProduct
open Impl.Theta Refine.Theta Refine.ThetaIsogeny Math

variable {F : Type*} [Field F]

/-! ### The operations of `Impl.Theta` on product points -/

/-- **The Hadamard transform tensorizes.** -/
theorem had_prod4 (θ : Fin 4 → F × F) :
    (prod4 θ).had = prod4 fun k => Theta1.had (θ k) := by
  ext i hi
  interval_cases i <;>
    simp only [P4.had_get0, P4.had_get1, P4.had_get2, P4.had_get3, P4.had_get4, P4.had_get5,
      P4.had_get6, P4.had_get7, P4.had_get8, P4.had_get9, P4.had_get10, P4.had_get11,
      P4.had_get12, P4.had_get13, P4.had_get14, P4.had_get15] <;>
    simp +decide [prod4_get, Fin.prod_univ_four, sel, Theta1.had] <;> ring

theorem sq_prod4 (θ : Fin 4 → F × F) : (prod4 θ).sq = prod4 fun k => Theta1.sq (θ k) := by
  ext i hi
  simp only [P4.sq, Vector.getElem_map, prod4_get _ _ hi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases i.testBit k <;> simp [sel, Theta1.sq, sq]

theorem mul_prod4 (θ η : Fin 4 → F × F) :
    (prod4 θ).mul (prod4 η) = prod4 fun k => Theta1.mul (θ k) (η k) := by
  ext i hi
  simp only [P4.mul, Vector.getElem_zipWith, prod4_get _ _ hi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases i.testBit k <;> simp [sel, Theta1.mul]

/-- Coordinatewise inverse. -/
def inv4 (P : P4 F) : P4 F := P.map (·⁻¹)

theorem inv_prod4 (θ : Fin 4 → F × F) : inv4 (prod4 θ) = prod4 fun k => Theta1.inv (θ k) := by
  ext i hi
  simp only [inv4, Vector.getElem_map, prod4_get _ _ hi, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases i.testBit k <;> simp [sel, Theta1.inv]

/-! ### Symmetric, nondegenerate product null points -/

theorem prod4_ne_zero {θ : Fin 4 → F × F} (h : ∀ k, (θ k).1 ≠ 0 ∧ (θ k).2 ≠ 0) (i : ℕ)
    (hi : i < 16) : (prod4 θ)[i] ≠ 0 := by
  rw [prod4_get _ _ hi]
  exact Finset.prod_ne_zero_iff.2 fun k _ => by cases i.testBit k <;> simp [sel, h k]

/-- A product point is `[i]`-symmetric when its factors are `θ₀, θ₁, θ₁, θ₀`. -/
theorem isSym_prod4 {θ : Fin 4 → F × F} (h03 : θ 3 = θ 0) (h12 : θ 2 = θ 1) :
    IsSym (prod4 θ) := by
  intro j
  fin_cases j <;> simp +decide [tau, prod4, Fin.prod_univ_four, sel, h03, h12, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff] <;> ring

theorem compress_ne_zero {X : P4 F} (hX : ∀ i (hi : i < 16), X[i] ≠ 0) (j : Fin 10) :
    X.compress[j] ≠ 0 := by
  simp only [P4.compress, Fin.getElem_fin, Vector.getElem_map]
  exact hX _ _

/-- If `X[i] · Y[i] = c` for every `i`, then `Y` is `c` times the coordinatewise inverse of `X`. -/
theorem eq_smul_inv4 {X Y : P4 F} {c : F} (hX : ∀ i (hi : i < 16), X[i] ≠ 0)
    (h : ∀ i (hi : i < 16), X[i] * Y[i] = c) : Y = (inv4 X).map (c * ·) := by
  ext i hi
  simp only [inv4, Vector.getElem_map]
  rw [← h i hi]
  field_simp [hX i hi]

theorem mul_smul_right (c : F) (P Q : P4 F) :
    P.mul (Q.map (c * ·)) = (P.mul Q).map (c * ·) := by
  ext i hi; simp only [mul_get _ _ _ hi, Vector.getElem_map]; ring

section Null
variable {N : Fin 4 → F × F} (hN : ∀ k, Theta1.Null (N k).1 (N k).2) (h03 : N 3 = N 0)
  (h12 : N 2 = N 1)
include hN

omit hN in
include h03 h12 in
/-- The compressed squared dual null point of a symmetric product. -/
theorem compress_sq_had :
    (prod4 N).compress.sq.had = (prod4 fun k => Theta1.had (Theta1.sq (N k))).compress := by
  rw [← C4.compress_decompress (C4.had _), C4.decompress_had, C4.decompress_sq,
    C4.decompress_compress (isSym_prod4 h03 h12), sq_prod4, had_prod4]

theorem null_ne_zero (k : Fin 4) : (N k).1 ≠ 0 ∧ (N k).2 ≠ 0 := ⟨(hN k).a0, (hN k).b0⟩

theorem dual_ne_zero (k : Fin 4) :
    (Theta1.had (Theta1.sq (N k))).1 ≠ 0 ∧ (Theta1.had (Theta1.sq (N k))).2 ≠ 0 :=
  ⟨by simpa [Theta1.had, Theta1.sq] using (hN k).plus,
    by simpa [Theta1.had, Theta1.sq] using (hN k).minus⟩

/-- The scalar by which `Struct4.double` on a product differs from the product of the
dimension-1 doublings: `∏ⱼ H(θ(0)²)ⱼ · ∏ⱼ θ(0)ⱼ` over the ten compressed coordinates. -/
def κ (N : Fin 4 → F × F) : F :=
  (∏ j : Fin 10, ((prod4 N).compress.sq.had)[j]) * ∏ j : Fin 10, (prod4 N).compress[j]

include h03 h12

theorem κ_ne_zero : κ N ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    (Finset.prod_ne_zero_iff.2 fun j _ => compress_ne_zero (prod4_ne_zero (null_ne_zero hN)) j)
  rw [compress_sq_had h03 h12]
  exact compress_ne_zero (prod4_ne_zero (dual_ne_zero hN)) j

theorem ofNull_invNull :
    (Struct4.ofNull (prod4 N)).invNull =
      (prod4 fun k => Theta1.inv (N k)).map ((∏ j : Fin 10, (prod4 N).compress[j]) * ·) := by
  rw [← inv_prod4]
  refine eq_smul_inv4 (prod4_ne_zero (null_ne_zero hN)) fun i hi => ?_
  have := decompress_mul_pseudoInv (prod4 N).compress i hi
  rw [C4.decompress_compress (isSym_prod4 h03 h12)] at this
  exact this

theorem ofNull_invDualSq :
    (Struct4.ofNull (prod4 N)).invDualSq =
      (prod4 fun k => Theta1.inv (Theta1.had (Theta1.sq (N k)))).map
        ((∏ j : Fin 10, ((prod4 N).compress.sq.had)[j]) * ·) := by
  rw [← inv_prod4]
  refine eq_smul_inv4 (prod4_ne_zero (dual_ne_zero hN)) fun i hi => ?_
  have := decompress_mul_pseudoInv (prod4 N).compress.sq.had i hi
  rw [C4.decompress_had, C4.decompress_sq, C4.decompress_compress (isSym_prod4 h03 h12),
    sq_prod4, had_prod4] at this
  exact this

/-- **Doubling on products.** For a symmetric product null point with nonzero coordinates
(and nonzero dual coordinates), `Struct4.double` on a product point is `κ N` times the product
of the dimension-1 doublings `Theta1.double`. -/
theorem double_prod4 (θ : Fin 4 → F × F) :
    (Struct4.ofNull (prod4 N)).double (prod4 θ) =
      (prod4 fun k => Theta1.double (N k) (θ k)).map (κ N * ·) := by
  rw [Struct4.double, ofNull_invDualSq hN h03 h12, ofNull_invNull hN h03 h12]
  simp only [sq_prod4, had_prod4, mul_prod4, mul_smul_right, had_smul, smul_mul]
  ext i hi
  simp only [Vector.getElem_map, κ, Theta1.double]
  ring

end Null

/-- **2-isogenies on products.** With the inverse dual null point of a product, `isogenyEval`
on a product point is the product of the dimension-1 evaluations `Theta1.eval`. -/
theorem isogenyEval_prod4 (I θ : Fin 4 → F × F) :
    isogenyEval (prod4 I) (prod4 θ) = prod4 fun k => Theta1.eval (I k) (θ k) := by
  rw [isogenyEval, sq_prod4, had_prod4, mul_prod4, had_prod4]
  rfl

/-! ### Geometric meaning: points of `E₀ × E₁ × E₂ × E₃` -/

theorem double_smul (S : Struct4 F) (c : F) (P : P4 F) :
    S.double (P.map (c * ·)) = (S.double P).map (c * c * (c * c) * ·) := by
  rw [Struct4.double, Struct4.double, sq_smul, had_smul, sq_smul, smul_mul, had_smul, smul_mul]

theorem isogenyEval_smul (I : P4 F) (c : F) (P : P4 F) :
    isogenyEval I (P.map (c * ·)) = (isogenyEval I P).map (c * c * ·) := by
  rw [isogenyEval, isogenyEval, sq_smul, had_smul, smul_mul, had_smul]

theorem map_map_mul (c d : F) (P : P4 F) : (P.map (d * ·)).map (c * ·) = P.map (c * d * ·) := by
  ext i hi; simp [mul_assoc]

/-- `Θ` is a theta point, for the product theta structure with null point `prod4 N`, of the
point `(P₀, P₁, P₂, P₃)` of `E₀ × E₁ × E₂ × E₃`, where `Eₖ` is the Montgomery curve of `N k`
(`Theta1.montA`). Theta points are projective: `Θ` is any nonzero multiple of a product of
dimension-1 theta points of the `Pₖ`. -/
def Rep4 (N : Fin 4 → F × F)
    (P : ∀ k, (Mont (Theta1.montA (N k).1 (N k).2)).toAffine.Point) (Θ : P4 F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∃ θ : Fin 4 → F × F,
    (∀ k, Theta1.ThetaRep (N k).1 (N k).2 (P k) (θ k)) ∧ Θ = (prod4 θ).map (c * ·)

variable [DecidableEq F]

/-- **`Struct4.double` computes `[2]` on `E₀ × E₁ × E₁ × E₀`.** -/
theorem double_rep4 {N : Fin 4 → F × F} (hN : ∀ k, Theta1.Null (N k).1 (N k).2)
    (h03 : N 3 = N 0) (h12 : N 2 = N 1)
    {P : ∀ k, (Mont (Theta1.montA (N k).1 (N k).2)).toAffine.Point} {Θ : P4 F}
    (h : Rep4 N P Θ) : Rep4 N (fun k => (2 : ℕ) • P k) ((Struct4.ofNull (prod4 N)).double Θ) := by
  obtain ⟨c, hc, θ, hθ, rfl⟩ := h
  refine ⟨c * c * (c * c) * κ N, mul_ne_zero (by simp [hc]) (κ_ne_zero hN h03 h12), _,
    fun k => Theta1.double_rep (hN k) (hθ k), ?_⟩
  rw [double_smul, double_prod4 hN h03 h12, map_map_mul]

/-- **`isogenyEval` computes the product of the theta 2-isogenies `Theta1.iso`.** Given, for
each factor, `(rₖ² : sₖ²) = (aₖ² + bₖ² : aₖ² - bₖ²)` and `s₀ₖ² = αₖ` (`Theta1.IsoData`), evaluating
with the inverse dual null point `∏ₖ (1/rₖ, 1/sₖ)` maps a theta point of `(P₀, …, P₃)` to one of
`(ψ₀ P₀, …, ψ₃ P₃)` on the product of the codomain curves, whose null point is
`∏ₖ (rₖ + sₖ, rₖ - sₖ)`. Each `ψₖ` is a group homomorphism with kernel `{0, (αₖ, 0)}`
(`Theta1.iso_eq_zero_iff`). -/
theorem isogenyEval_rep4 {N R : Fin 4 → F × F} {s₀ : Fin 4 → F}
    (hd : ∀ k, Theta1.IsoData (N k).1 (N k).2 (R k).1 (R k).2 (s₀ k))
    {P : ∀ k, (Mont (Theta1.montA (N k).1 (N k).2)).toAffine.Point} {Θ : P4 F}
    (h : Rep4 N P Θ) :
    Rep4 (fun k => ((R k).1 + (R k).2, (R k).1 - (R k).2)) (fun k => Theta1.iso (hd k) (P k))
      (isogenyEval (prod4 fun k => Theta1.inv (R k)) Θ) := by
  obtain ⟨c, hc, θ, hθ, rfl⟩ := h
  refine ⟨c * c, mul_ne_zero hc hc, _, fun k => Theta1.iso_rep (hd k) (hθ k), ?_⟩
  rw [isogenyEval_smul, isogenyEval_prod4]

/-! ### Projective product points

Theta points are projective, and the structures of `Impl.Theta` carry inverses only up to
scalars. `Sim X θ` says that `X` is a nonzero multiple of the product point `prod4 θ`. -/

omit [DecidableEq F]

/-- `X` is a nonzero multiple of the product point `prod4 θ`. -/
def Sim (X : P4 F) (θ : Fin 4 → F × F) : Prop := ∃ c : F, c ≠ 0 ∧ X = (prod4 θ).map (c * ·)

theorem sim_prod4 (θ : Fin 4 → F × F) : Sim (prod4 θ) θ :=
  ⟨1, one_ne_zero, by ext i hi; simp⟩

theorem rep4_iff {N : Fin 4 → F × F}
    {P : ∀ k, (Mont (Theta1.montA (N k).1 (N k).2)).toAffine.Point} {Θ : P4 F} :
    Rep4 N P Θ ↔ ∃ θ : Fin 4 → F × F,
      (∀ k, Theta1.ThetaRep (N k).1 (N k).2 (P k) (θ k)) ∧ Sim Θ θ :=
  ⟨fun ⟨c, hc, θ, hθ, h⟩ => ⟨θ, hθ, c, hc, h⟩, fun ⟨θ, hθ, c, hc, h⟩ => ⟨c, hc, θ, hθ, h⟩⟩

theorem Sim.had {X : P4 F} {θ : Fin 4 → F × F} (h : Sim X θ) :
    Sim X.had fun k => Theta1.had (θ k) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, by rw [had_smul, had_prod4]⟩

theorem Sim.sq {X : P4 F} {θ : Fin 4 → F × F} (h : Sim X θ) :
    Sim X.sq fun k => Theta1.sq (θ k) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c * c, mul_ne_zero hc hc, by rw [sq_smul, sq_prod4]⟩

theorem Sim.mul {X Y : P4 F} {θ η : Fin 4 → F × F} (h : Sim X θ) (h' : Sim Y η) :
    Sim (X.mul Y) fun k => Theta1.mul (θ k) (η k) := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := h'
  exact ⟨c * d, mul_ne_zero hc hd, by rw [smul_mul, mul_smul_right, mul_prod4, map_map_mul]⟩

theorem Sim.ne_zero {X : P4 F} {θ : Fin 4 → F × F} (h : Sim X θ)
    (hθ : ∀ k, (θ k).1 ≠ 0 ∧ (θ k).2 ≠ 0) (i : ℕ) (hi : i < 16) : X[i] ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [Vector.getElem_map]
  exact mul_ne_zero hc (prod4_ne_zero hθ i hi)

theorem Sim.isSym {X : P4 F} {θ : Fin 4 → F × F} (h : Sim X θ) (h03 : θ 3 = θ 0)
    (h12 : θ 2 = θ 1) : IsSym X := by
  obtain ⟨c, hc, rfl⟩ := h
  intro j
  have := isSym_prod4 h03 h12 j
  simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢
  rw [this]

/-- The pseudo-inverse of a symmetric product point is the product of the inverses. -/
theorem Sim.pseudoInv {X : P4 F} {θ : Fin 4 → F × F} (h : Sim X θ)
    (hθ : ∀ k, (θ k).1 ≠ 0 ∧ (θ k).2 ≠ 0) (hs : IsSym X) :
    Sim (C4.decompress X.compress.pseudoInv) fun k => Theta1.inv (θ k) := by
  have hX := h.ne_zero hθ
  have hY : C4.decompress X.compress.pseudoInv = (inv4 X).map ((∏ j : Fin 10, X.compress[j]) * ·) :=
    eq_smul_inv4 hX fun i hi => by
      have := decompress_mul_pseudoInv X.compress i hi
      rwa [C4.decompress_compress hs] at this
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨(∏ j : Fin 10, (P4.compress ((prod4 θ).map (c * ·)))[j]) * c⁻¹,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => compress_ne_zero hX j) (inv_ne_zero hc), ?_⟩
  rw [hY, ← inv_prod4]
  ext i hi
  simp only [inv4, Vector.getElem_map, mul_inv]
  ring

/-- A theta structure for the product of the curves of the null points `N k`: its null point
is the product null point, and its two auxiliary points are the inverses they should be, all up
to scalars. -/
structure ProdStruct (S : Struct4 F) (N : Fin 4 → F × F) : Prop where
  null : Sim S.null N
  invNull : Sim S.invNull fun k => Theta1.inv (N k)
  invDualSq : Sim S.invDualSq fun k => Theta1.inv (Theta1.had (Theta1.sq (N k)))

theorem prodStruct_ofNull {N : Fin 4 → F × F} (hN : ∀ k, Theta1.Null (N k).1 (N k).2)
    (h03 : N 3 = N 0) (h12 : N 2 = N 1) : ProdStruct (Struct4.ofNull (prod4 N)) N where
  null := sim_prod4 N
  invNull := ⟨_, Finset.prod_ne_zero_iff.2 fun j _ =>
    compress_ne_zero (prod4_ne_zero (null_ne_zero hN)) j, ofNull_invNull hN h03 h12⟩
  invDualSq := ⟨_, Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [compress_sq_had h03 h12]; exact compress_ne_zero (prod4_ne_zero (dual_ne_zero hN)) j,
    ofNull_invDualSq hN h03 h12⟩

/-- **The codomain structure.** If `I` is, up to a scalar, the product `∏ₖ Jₖ` of inverse dual
null points, then `Struct4.ofInvDual I` is a theta structure for the product of the curves
with null points `H(Jₖ⁻¹)`. -/
theorem prodStruct_ofInvDual {I : P4 F} {J : Fin 4 → F × F} (h : Sim I J)
    (hJ : ∀ k, (J k).1 ≠ 0 ∧ (J k).2 ≠ 0) (h03 : J 3 = J 0) (h12 : J 2 = J 1)
    (hN : ∀ k, Theta1.Null (Theta1.had (Theta1.inv (J k))).1 (Theta1.had (Theta1.inv (J k))).2) :
    ProdStruct (Struct4.ofInvDual I) fun k => Theta1.had (Theta1.inv (J k)) := by
  have hnull : Sim (C4.decompress I.compress.pseudoInv.had)
      fun k => Theta1.had (Theta1.inv (J k)) := by
    rw [C4.decompress_had]
    exact (h.pseudoInv hJ (h.isSym h03 h12)).had
  constructor
  · exact hnull
  · have := hnull.pseudoInv (null_ne_zero hN) (C4.decompress_isSym _)
    rwa [C4.compress_decompress] at this
  · have := hnull.sq.had.pseudoInv (dual_ne_zero hN)
      (by rw [← C4.decompress_sq, ← C4.decompress_had]; exact C4.decompress_isSym _)
    rwa [← C4.decompress_sq, ← C4.decompress_had, C4.compress_decompress] at this

/-- Doubling with any product theta structure is the product of the dimension-1 doublings. -/
theorem ProdStruct.double {S : Struct4 F} {N : Fin 4 → F × F} (hS : ProdStruct S N) {X : P4 F}
    {θ : Fin 4 → F × F} (h : Sim X θ) : Sim (S.double X) fun k => Theta1.double (N k) (θ k) :=
  ((h.sq.had.sq.mul hS.invDualSq).had).mul hS.invNull

theorem Sim.isogenyEval {I X : P4 F} {J θ : Fin 4 → F × F} (hI : Sim I J) (h : Sim X θ) :
    Sim (isogenyEval I X) fun k => Theta1.eval (J k) (θ k) :=
  (h.sq.had.mul hI).had

/-! ### Algorithm 4 (`WeilCodomain`) on products -/

/-- **Algorithm 4 on products.** Let `(1/rₖ, 1/sₖ)` be the inverse dual null points of the
factors, with `(r₃, s₃) = (r₀, s₀)` and `(r₂, s₂) = (r₁, s₁)`. If `P` is a product point whose
factor 2 is proportional to `(r₂, s₂)` and `Q` one whose factor 3 is proportional to
`(r₃, s₃)`, with all coordinates nonzero, then `weilCodomain P Q` is a nonzero multiple of the
product inverse dual null point. The other factors of `P` and `Q` are arbitrary: they
cancel. -/
theorem weilCodomain_sim {R p q : Fin 4 → F × F} {μ ν : F} {P Q : P4 F}
    (hR : ∀ k, (R k).1 ≠ 0 ∧ (R k).2 ≠ 0) (h03 : R 3 = R 0) (h12 : R 2 = R 1)
    (hP : Sim P p) (hQ : Sim Q q) (hp0 : ∀ k, (p k).1 ≠ 0 ∧ (p k).2 ≠ 0)
    (hq0 : ∀ k, (q k).1 ≠ 0 ∧ (q k).2 ≠ 0)
    (hp : p 2 = (μ * (R 2).1, μ * (R 2).2)) (hq : q 3 = (ν * (R 3).1, ν * (R 3).2)) :
    Sim (weilCodomain P Q) fun k => Theta1.inv (R k) := by
  have hRe : R = ![((R 0).1, (R 0).2), ((R 1).1, (R 1).2), ((R 1).1, (R 1).2),
      ((R 0).1, (R 0).2)] := by
    funext k; fin_cases k <;> simp [h03, h12]
  have hPn := hP.ne_zero hp0
  have hQn := hQ.ne_zero hq0
  have hW0 : (weilCodomain P Q)[0] ≠ 0 := by
    rw [weilCodomain_get0]
    simp [hPn, hQn]
  obtain ⟨a, ha, rfl⟩ := hP
  obtain ⟨b, hb, rfl⟩ := hQ
  rw [h12] at hp; rw [h03] at hq
  have key := weilCodomain_mul ((prod4 p).map (a * ·)) ((prod4 q).map (b * ·))
    (r0 := (R 0).1) (s0 := (R 0).2) (r1 := (R 1).1) (s1 := (R 1).2)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hp]; ring)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hp]; ring)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hp]; ring)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hp]; ring)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hp]; ring)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hp]; ring)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hq]; ring)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hq]; ring)
    (by simp +decide [prod4_get, Fin.prod_univ_four, sel, hq]; ring)
  rw [← hRe] at key
  refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hR 0).1 (hR 1).1) (hR 1).1)
    (hR 0).1) hW0, ?_⟩
  rw [← inv_prod4]
  exact eq_smul_inv4 (prod4_ne_zero hR) key

/-! ### A whole 2-isogeny step on products -/

/-- The condition on a kernel generator in dimension 1: `H(θ²)` is proportional to `(r, s)`
exactly when the second theta coordinate of the image under the 2-isogeny vanishes. -/
theorem eval_snd_eq_zero_iff {r s : F} (hr : r ≠ 0) (hs : s ≠ 0) (θ : F × F) :
    (Theta1.eval (Theta1.inv (r, s)) θ).2 = 0 ↔
      ∃ μ, Theta1.had (Theta1.sq θ) = (μ * r, μ * s) := by
  simp only [Theta1.eval, Theta1.had, Theta1.mul, Theta1.inv, Theta1.sq]
  constructor
  · intro h
    refine ⟨(θ.1 ^ 2 + θ.2 ^ 2) * r⁻¹, Prod.ext (by field_simp) ?_⟩
    have : (θ.1 ^ 2 - θ.2 ^ 2) * s⁻¹ = (θ.1 ^ 2 + θ.2 ^ 2) * r⁻¹ := by linear_combination -h
    simp only
    rw [← this]; field_simp
  · rintro ⟨μ, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [h1, h2]; field_simp; ring

/-- **A 2-isogeny step of the dimension-4 chain, on products.** Let each factor have a theta
2-isogeny (`Theta1.IsoData`: `(rₖ² : sₖ²) = (aₖ² + bₖ² : aₖ² - bₖ²)`), symmetric in the factors.
Let `K₁`, `K₂` be product points such that `H(K₁²)` is proportional to `(r₂, s₂)` in factor 2
and `H(K₂²)` to `(r₃, s₃)` in factor 3 (by `eval_snd_eq_zero_iff`: the image of that factor has
second theta coordinate `0`), with all coordinates of `H(K₁²)`, `H(K₂²)` nonzero. Then
`isogenyCodomain K₁ K₂` (Algorithm 4 followed by `Struct4.ofInvDual`) returns

* a theta structure of the product of the codomain curves, whose null points are
  `(rₖ + sₖ, rₖ - sₖ)`;
* the product inverse dual null point `∏ₖ (1/rₖ, 1/sₖ)`, up to a scalar, with which
  `isogenyEval` computes the product of the 2-isogenies (`Rep4.isogenyEval`). -/
theorem isogenyCodomain_prod {N R : Fin 4 → F × F} {s₀ : Fin 4 → F}
    (hd : ∀ k, Theta1.IsoData (N k).1 (N k).2 (R k).1 (R k).2 (s₀ k))
    (h03 : R 3 = R 0) (h12 : R 2 = R 1) {K₁ K₂ : P4 F} {t₁ t₂ : Fin 4 → F × F} {μ ν : F}
    (h₁ : Sim K₁ t₁) (h₂ : Sim K₂ t₂)
    (ht₁ : ∀ k, (Theta1.had (Theta1.sq (t₁ k))).1 ≠ 0 ∧ (Theta1.had (Theta1.sq (t₁ k))).2 ≠ 0)
    (ht₂ : ∀ k, (Theta1.had (Theta1.sq (t₂ k))).1 ≠ 0 ∧ (Theta1.had (Theta1.sq (t₂ k))).2 ≠ 0)
    (hk₁ : Theta1.had (Theta1.sq (t₁ 2)) = (μ * (R 2).1, μ * (R 2).2))
    (hk₂ : Theta1.had (Theta1.sq (t₂ 3)) = (ν * (R 3).1, ν * (R 3).2)) :
    ProdStruct (isogenyCodomain K₁ K₂).1 (fun k => ((R k).1 + (R k).2, (R k).1 - (R k).2)) ∧
      Sim (isogenyCodomain K₁ K₂).2 fun k => Theta1.inv (R k) := by
  have hR : ∀ k, (R k).1 ≠ 0 ∧ (R k).2 ≠ 0 := fun k => ⟨(hd k).r0, (hd k).s0⟩
  have hI : Sim (weilCodomain K₁.sq.had K₂.sq.had) fun k => Theta1.inv (R k) :=
    weilCodomain_sim hR h03 h12 h₁.sq.had h₂.sq.had ht₁ ht₂ hk₁ hk₂
  have hN' : (fun k => Theta1.had (Theta1.inv (Theta1.inv (R k)))) =
      fun k => ((R k).1 + (R k).2, (R k).1 - (R k).2) := by
    funext k; simp [Theta1.had, Theta1.inv]
  refine ⟨?_, hI⟩
  have := prodStruct_ofInvDual hI
    (fun k => ⟨by simpa [Theta1.inv] using (hR k).1, by simpa [Theta1.inv] using (hR k).2⟩)
    (by simp only [h03]) (by simp only [h12])
    (fun k => by
      have := (hd k).cod
      simpa [Theta1.had, Theta1.inv] using this)
  rw [hN'] at this
  exact this

/-- The Lemma H.5(2) quadrics hold at every symmetric product null point: the hypothesis
`MikeModel.weilQuadrics` is true on products of elliptic curves. -/
theorem weilQuadrics_prod4 {N : Fin 4 → F × F} (h03 : N 3 = N 0) (h12 : N 2 = N 1) :
    Invariants.WeilQuadrics (fn (prod4 N)) := by
  constructor <;>
    simp +decide [fn, prod4, Fin.prod_univ_four, sel, h03, h12, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff] <;> ring

section Geometric
variable [DecidableEq F] {N : Fin 4 → F × F}
  {P : ∀ k, (Mont (Theta1.montA (N k).1 (N k).2)).toAffine.Point} {Θ : P4 F}

/-- **Doubling with any product theta structure computes `[2]` on every factor.** This
applies to the structures returned by `isogenyCodomain_prod`, so along a chain. -/
theorem ProdStruct.double_rep4 {S : Struct4 F} (hS : ProdStruct S N)
    (hN : ∀ k, Theta1.Null (N k).1 (N k).2) (h : Rep4 N P Θ) :
    Rep4 N (fun k => (2 : ℕ) • P k) (S.double Θ) := by
  obtain ⟨θ, hθ, hs⟩ := rep4_iff.1 h
  exact rep4_iff.2 ⟨_, fun k => Theta1.double_rep (hN k) (hθ k), hS.double hs⟩

/-- **Evaluation with a product inverse dual null point computes the product of the theta
2-isogenies**, whatever the scalar. -/
theorem Rep4.isogenyEval {R : Fin 4 → F × F} {s₀ : Fin 4 → F}
    (hd : ∀ k, Theta1.IsoData (N k).1 (N k).2 (R k).1 (R k).2 (s₀ k)) {I : P4 F}
    (hI : Sim I fun k => Theta1.inv (R k)) (h : Rep4 N P Θ) :
    Rep4 (fun k => ((R k).1 + (R k).2, (R k).1 - (R k).2)) (fun k => Theta1.iso (hd k) (P k))
      (Impl.Theta.isogenyEval I Θ) := by
  obtain ⟨θ, hθ, hs⟩ := rep4_iff.1 h
  exact rep4_iff.2 ⟨_, fun k => Theta1.iso_rep (hd k) (hθ k), hI.isogenyEval hs⟩

/-- **The kernel condition of `isogenyCodomain_prod`, on points.** If `θ` represents `T` and
`H(θ²) = μ · (r, s)` (the condition on factor 2 of `K₁` and factor 3 of `K₂`), then `[4]T` is
the kernel generator `(α, 0)` of `ψ = Theta1.iso hd`, and `[2]ψ(T)` is the kernel generator of
the codomain: `T` is an 8-torsion point above the kernel, and `ψ(T)` a 4-torsion point above the
kernel of the next step (`Theta1.kernel_cond`; `Theta1.cond_of_two_nsmul` for the converse). -/
theorem kernel_cond_factor {a b r s s₀ : F} (hd : Theta1.IsoData a b r s s₀)
    {T : (Mont (Theta1.montA a b)).toAffine.Point} {θ : F × F} (h : Theta1.ThetaRep a b T θ)
    {μ : F} (hk : Theta1.had (Theta1.sq θ) = (μ * r, μ * s)) :
    (4 : ℕ) • T = Theta1.kerPt hd.null ∧ (2 : ℕ) • Theta1.iso hd T = Theta1.kerPt hd.cod :=
  Theta1.kernel_cond hd h ((eval_snd_eq_zero_iff hd.r0 hd.s0 θ).2 ⟨μ, hk⟩)

end Geometric

/-! The hypotheses are satisfiable. Over `𝔽₂₃`, the null point `(1 : 9)` has a 2-isogeny with
`r = 6`, `s = 9`, `s₀ = 5` (`α = 2`), and the theta point `(16 : 21)` satisfies the kernel
condition of `isogenyCodomain_prod`: `H(θ²) = 5 · (r, s)`. So all the theorems above apply to
the constant product null point `fun _ => (1, 9)`. -/
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

example : Theta1.IsoData (1 : ZMod 23) 9 6 9 5 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide,
    by rw [Theta1.α, eq_div_iff (by decide)]; decide⟩

example : Theta1.had (Theta1.sq ((16, 21) : ZMod 23 × ZMod 23)) = (5 * 6, 5 * 9) := by
  decide

end MikeVerification.Refine.ThetaProduct
