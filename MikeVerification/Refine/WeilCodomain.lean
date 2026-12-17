import MikeVerification.Refine.Theta
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Refinement: product theta points and Algorithm 4

The product point `prod4 θ` of four dimension-1 theta points (`θ_i = ∏ₖ θ⁽ᵏ⁾_{iₖ}`, `iₖ` bit `k`
of `i`), and the polynomial identity behind Algorithm 4 (`weilCodomain`) on products
(`weilCodomain_mul`): if the coordinates read by Algorithm 4 have the ratios of a product
`(r₀, s₀), (r₁, s₁), (r₁, s₁), (r₀, s₀)`, then its output is proportional to the inverse of that
product. `Refine/ThetaProduct.lean` uses it for `weilCodomain_sim`.

The identity is proved by explicit `linear_combination` certificates (computed with a computer
algebra system), one per output coordinate. It is kept in its own file because it is slow to
elaborate.
-/

namespace MikeVerification.Refine.ThetaProduct
open Impl.Theta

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

/-! The sixteen coordinates of `weilCodomain`, written out. -/

theorem weilCodomain_get0 (P Q : P4 F) : (weilCodomain P Q)[0] =
    (((((((P[12] * P[5]) * Q[1]) * P[9]) * P[11]) * Q[15]) * Q[14]) * P[6]) * P[4] := rfl

theorem weilCodomain_get1 (P Q : P4 F) : (weilCodomain P Q)[1] =
    (P[12] * P[5]) * ((((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) * P[13]) * Q[9]) := rfl

theorem weilCodomain_get2 (P Q : P4 F) : (weilCodomain P Q)[2] =
    (((((((P[12] * P[5]) * Q[1]) * P[9]) * P[11]) * Q[15]) * Q[14]) * P[6]) * P[0] := rfl

theorem weilCodomain_get3 (P Q : P4 F) : (weilCodomain P Q)[3] =
    (P[8] * P[5]) * ((((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) * P[13]) * Q[9]) := rfl

theorem weilCodomain_get4 (P Q : P4 F) : (weilCodomain P Q)[4] =
    (((((((P[12] * P[5]) * Q[1]) * P[9]) * P[11]) * Q[15]) * Q[14]) * P[6]) * P[0] := rfl

theorem weilCodomain_get5 (P Q : P4 F) : (weilCodomain P Q)[5] =
    P[12] * (((((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) * P[13]) * Q[9]) * P[1]) := rfl

theorem weilCodomain_get6 (P Q : P4 F) : (weilCodomain P Q)[6] =
    ((((((P[12] * P[5]) * Q[1]) * P[9]) * P[11]) * Q[15]) * Q[14]) * (P[0] * P[2]) := rfl

theorem weilCodomain_get7 (P Q : P4 F) : (weilCodomain P Q)[7] =
    (((((P[12] * P[5]) * Q[1]) * P[9]) * P[11]) * Q[15]) * ((P[0] * P[2]) * Q[6]) := rfl

theorem weilCodomain_get8 (P Q : P4 F) : (weilCodomain P Q)[8] =
    (P[12] * P[5]) * ((((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) * P[13]) * Q[9]) := rfl

theorem weilCodomain_get9 (P Q : P4 F) : (weilCodomain P Q)[9] =
    ((P[12] * P[5]) * Q[1]) * (((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) * P[13]) := rfl

theorem weilCodomain_get10 (P Q : P4 F) : (weilCodomain P Q)[10] =
    P[12] * (((((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) * P[13]) * Q[9]) * P[1]) := rfl

theorem weilCodomain_get11 (P Q : P4 F) : (weilCodomain P Q)[11] =
    (((P[12] * P[5]) * Q[1]) * P[9]) * ((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) := rfl

theorem weilCodomain_get12 (P Q : P4 F) : (weilCodomain P Q)[12] =
    (P[8] * P[5]) * ((((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) * P[13]) * Q[9]) := rfl

theorem weilCodomain_get13 (P Q : P4 F) : (weilCodomain P Q)[13] =
    (((P[12] * P[5]) * Q[1]) * P[9]) * ((((P[0] * P[2]) * Q[6]) * Q[7]) * P[15]) := rfl

theorem weilCodomain_get14 (P Q : P4 F) : (weilCodomain P Q)[14] =
    (((((P[12] * P[5]) * Q[1]) * P[9]) * P[11]) * Q[15]) * ((P[0] * P[2]) * Q[6]) := rfl

theorem weilCodomain_get15 (P Q : P4 F) : (weilCodomain P Q)[15] =
    ((((P[12] * P[5]) * Q[1]) * P[9]) * P[11]) * (((P[0] * P[2]) * Q[6]) * Q[7]) := rfl

-- Every `P[k]` in the certificates below elaborates an index bound.
set_option maxHeartbeats 1600000 in
/-- Algorithm 4, generically: if the coordinates of `P` satisfy `P_{i+4} / P_i = s₁ / r₁` and
those of `Q` satisfy `Q_{i+8} / Q_i = s₀ / r₀`, on the nine index pairs that Algorithm 4 reads,
then `weilCodomain P Q` is proportional to the inverse of the product point of
`(r₀, s₀), (r₁, s₁), (r₁, s₁), (r₀, s₀)`. -/
theorem weilCodomain_mul (P Q : P4 F) {r0 s0 r1 s1 : F}
    (hP0 : P[4] * r1 = P[0] * s1) (hP1 : P[5] * r1 = P[1] * s1) (hP8 : P[12] * r1 = P[8] * s1)
    (hP9 : P[13] * r1 = P[9] * s1) (hP11 : P[15] * r1 = P[11] * s1)
    (hP2 : P[6] * r1 = P[2] * s1) (hQ1 : Q[9] * r0 = Q[1] * s0) (hQ7 : Q[15] * r0 = Q[7] * s0)
    (hQ6 : Q[14] * r0 = Q[6] * s0) (i : ℕ) (hi : i < 16) :
    (prod4 ![(r0, s0), (r1, s1), (r1, s1), (r0, s0)])[i] * (weilCodomain P Q)[i] =
      r0 * r1 * r1 * r0 * (weilCodomain P Q)[0] := by
  interval_cases i <;>
    simp +decide only [weilCodomain_get0, weilCodomain_get1, weilCodomain_get2,
      weilCodomain_get3, weilCodomain_get4, weilCodomain_get5, weilCodomain_get6,
      weilCodomain_get7, weilCodomain_get8, weilCodomain_get9, weilCodomain_get10,
      weilCodomain_get11, weilCodomain_get12, weilCodomain_get13, weilCodomain_get14,
      weilCodomain_get15, prod4_get, Fin.prod_univ_four, sel, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true, ite_false]
  · linear_combination (P[0] * P[12] * P[13] * P[15] * P[2] * P[5] * Q[6] * Q[7] * r1^2 * s0) *
      hQ1 + (P[0] * P[12] * P[15] * P[2] * P[5] * Q[1] * Q[6] * Q[7] * r1 * s0^2) * hP9 + (P[0] *
      P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11 + (-P[0] * P[11] * P[12] *
      P[2] * P[5] * P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11] * P[12] * P[2] * P[5] *
      P[9] * Q[1] * Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] *
      Q[15] * r0^2 * s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 *
      r1) * hP0
  · linear_combination (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) *
      hP0
  · linear_combination (-P[0] * P[13] * P[15] * P[2] * P[5] * Q[6] * Q[7] * Q[9] * r0 * r1 * s0) *
      hP8 + (P[0] * P[12] * P[13] * P[15] * P[2] * P[5] * Q[6] * Q[7] * r1^2 * s0) * hQ1 + (P[0] *
      P[12] * P[15] * P[2] * P[5] * Q[1] * Q[6] * Q[7] * r1 * s0^2) * hP9 + (P[0] * P[12] * P[2] *
      P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11 + (-P[0] * P[11] * P[12] * P[2] * P[5] *
      P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] *
      Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 *
      s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) *
      hP0
  · linear_combination (-P[0] * P[12] * P[13] * P[15] * P[2] * Q[6] * Q[7] * Q[9] * r0 * r1 * s0)
      * hP1 + (P[0] * P[12] * P[13] * P[15] * P[2] * P[5] * Q[6] * Q[7] * r1^2 * s0) * hQ1 + (P[0] *
      P[12] * P[15] * P[2] * P[5] * Q[1] * Q[6] * Q[7] * r1 * s0^2) * hP9 + (P[0] * P[12] * P[2] *
      P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11 + (-P[0] * P[11] * P[12] * P[2] * P[5] *
      P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] *
      Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 *
      s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * s1) *
      hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[15] * r0 * s1^2) *
      hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * s1) * hP2 + (-P[11] *
      P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (P[0] * P[12] * P[13] * P[15] * P[2] * P[5] * Q[6] * Q[7] * r1^2 * s0) *
      hQ1 + (P[0] * P[12] * P[15] * P[2] * P[5] * Q[1] * Q[6] * Q[7] * r1 * s0^2) * hP9 + (P[0] *
      P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11 + (-P[0] * P[11] * P[12] *
      P[2] * P[5] * P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11] * P[12] * P[2] * P[5] *
      P[9] * Q[1] * Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] *
      Q[15] * r0^2 * s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 *
      r1) * hP0
  · linear_combination (P[0] * P[12] * P[15] * P[2] * P[5] * Q[1] * Q[6] * Q[7] * r1 * s0^2) * hP9
      + (P[0] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11 + (-P[0] * P[11] *
      P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11] * P[12] * P[2] *
      P[5] * P[9] * Q[1] * Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] *
      Q[14] * Q[15] * r0^2 * s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] *
      r0^2 * r1) * hP0
  · linear_combination (-P[0] * P[12] * P[13] * P[15] * P[2] * Q[6] * Q[7] * Q[9] * r0 * r1 * s0)
      * hP1 + (P[0] * P[12] * P[13] * P[15] * P[2] * P[5] * Q[6] * Q[7] * r1^2 * s0) * hQ1 + (P[0] *
      P[12] * P[15] * P[2] * P[5] * Q[1] * Q[6] * Q[7] * r1 * s0^2) * hP9 + (P[0] * P[12] * P[2] *
      P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11 + (-P[0] * P[11] * P[12] * P[2] * P[5] *
      P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] *
      Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 *
      s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (P[0] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11
      + (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11]
      * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] *
      P[9] * Q[1] * Q[14] * Q[15] * r0^2 * s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] *
      Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (-P[0] * P[13] * P[15] * P[2] * P[5] * Q[6] * Q[7] * Q[9] * r0 * r1 * s0) *
      hP8 + (P[0] * P[12] * P[13] * P[15] * P[2] * P[5] * Q[6] * Q[7] * r1^2 * s0) * hQ1 + (P[0] *
      P[12] * P[15] * P[2] * P[5] * Q[1] * Q[6] * Q[7] * r1 * s0^2) * hP9 + (P[0] * P[12] * P[2] *
      P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11 + (-P[0] * P[11] * P[12] * P[2] * P[5] *
      P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] *
      Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 *
      s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (P[0] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * Q[7] * s0^2 * s1) * hP11
      + (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * s0 * s1^2) * hQ7 + (-P[0] * P[11]
      * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[15] * r0 * s1^2) * hQ6 + (-P[0] * P[11] * P[12] * P[5] *
      P[9] * Q[1] * Q[14] * Q[15] * r0^2 * s1) * hP2 + (-P[11] * P[12] * P[5] * P[6] * P[9] * Q[1] *
      Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[15] * r0 * s1^2) *
      hQ6 + (-P[0] * P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * s1) * hP2 + (-P[11] *
      P[12] * P[5] * P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) * hP0
  · linear_combination (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[6] * s0 * s1^2) *
      hQ7 + (-P[0] * P[11] * P[12] * P[2] * P[5] * P[9] * Q[1] * Q[15] * r0 * s1^2) * hQ6 + (-P[0] *
      P[11] * P[12] * P[5] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * s1) * hP2 + (-P[11] * P[12] * P[5] *
      P[6] * P[9] * Q[1] * Q[14] * Q[15] * r0^2 * r1) * hP0

end MikeVerification.Refine.ThetaProduct
