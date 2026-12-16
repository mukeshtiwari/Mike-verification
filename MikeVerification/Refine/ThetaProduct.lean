import MikeVerification.Refine.Theta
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

Not covered: the codomain computation of Algorithm 4 (`weilCodomain`) on products, the
dimension-2 formulas of the gluing (`Struct2`, `twoIsogeny`), and anything about fourfolds
that are not products, which is where MIKE's chain lives after the gluing.
-/

namespace MikeVerification.Refine.ThetaProduct
open Impl.Theta Refine.Theta Refine.ThetaIsogeny Math

variable {F : Type*} [Field F]

/-- The coordinate of a dimension-1 theta point at index bit `b`. -/
def sel (θ : F × F) (b : Bool) : F := if b then θ.2 else θ.1

/-- The product of four dimension-1 theta points: `θ_i = ∏ₖ θ⁽ᵏ⁾_{iₖ}`, with `iₖ` bit `k` of
`i` (the indexing `i = i₀ + 2 i₁ + 4 i₂ + 8 i₃` of `Impl.Theta`). -/
def prod4 (θ : Fin 4 → F × F) : P4 F :=
  Vector.ofFn fun i : Fin 16 => ∏ k : Fin 4, sel (θ k) ((i : ℕ).testBit k)

theorem prod4_get (θ : Fin 4 → F × F) (i : ℕ) (hi : i < 16) :
    (prod4 θ)[i] = ∏ k : Fin 4, sel (θ k) (i.testBit k) := by
  simp [prod4]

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
each factor, `rₖ² = aₖ² + bₖ²`, `sₖ² = aₖ² - bₖ²` and `s₀ₖ² = αₖ` (`Theta1.IsoData`), evaluating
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

/-! The hypotheses are satisfiable: over `𝔽₁₁`, the null point `(1 : 6)` has a 2-isogeny with
`r = 2`, `s = 3`, `s₀ = 2` (`α = 4`), so `double_rep4` and `isogenyEval_rep4` apply to the
constant product null point `fun _ => (1, 6)`. -/
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

example : Theta1.IsoData (1 : ZMod 11) 6 2 3 2 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide,
    by rw [Theta1.α, eq_div_iff (by decide)]; decide⟩

end MikeVerification.Refine.ThetaProduct
