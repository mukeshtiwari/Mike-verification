import MikeVerification.Math.Isogeny4
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# The Montgomery coefficients of a curve (Remark 4.1)

A curve has up to six Montgomery coefficients `A`, one pair `±A` for each point of order 2
placed at `(0, 0)`: they are the roots of `256 (A² - 3)³ = j (A² - 4)`. `NormaliseMontgomery`
picks a canonical one. The implementation computes them from the abscissa `t` of a point of
order 4 whose double is not `(0, 0)`.

* `jMont A = 256 (A² - 3)³ / (A² - 4)` is the `j`-invariant of `y² = x³ + A x² + x` (`Mont_j`).
* `c0 t`, `c1 t`, `c2 i t` are the three coefficients up to sign computed by the
  implementation; `c1 t` is the coefficient of the curve itself (`eq_c1_of_rel`).
* `jMont_eq_iff` (**these are all of them**): for `c² ≠ 4`,
  `jMont c = jMont (c1 t)` iff `c` is one of `± c0 t`, `± c1 t`, `± c2 i t`.

`Refine.Normalise` uses this to specify `Impl.Mike.normalise`.
-/

namespace MikeVerification.Math
namespace Montgomery
open Isogeny4
variable {F : Type*} [Field F]

/-- The `j`-invariant of the Montgomery curve `y² = x³ + A x² + x`. -/
def jMont (A : F) : F := 256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4)

theorem Mont_c₄ (A : F) : (Mont A).c₄ = 16 * (A ^ 2 - 3) := by
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

/-- `jMont` is Mathlib's `j`-invariant. -/
theorem Mont_j (A : F) [h : (Mont A).IsElliptic] : (Mont A).j = jMont A := by
  obtain ⟨h2, hA⟩ := (Mont_isElliptic_iff A).mp h
  have hA' : A ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hA
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', W_Δ, Mont_c₄,
    jMont]
  field_simp
  ring

theorem jMont_neg (A : F) : jMont (-A) = jMont A := by simp [jMont]

/-- Two Montgomery curves have the same `j`-invariant iff their coefficients satisfy a cubic
relation in `A²`. -/
theorem jMont_eq_jMont_iff (h2 : (2 : F) ≠ 0) {c A : F} (hc : c ^ 2 ≠ 4) (hA : A ^ 2 ≠ 4) :
    jMont c = jMont A ↔ (c ^ 2 - 3) ^ 3 * (A ^ 2 - 4) - (A ^ 2 - 3) ^ 3 * (c ^ 2 - 4) = 0 := by
  have h256 : (256 : F) ≠ 0 := by
    rw [show (256 : F) = 2 ^ 8 by norm_num]; exact pow_ne_zero _ h2
  rw [jMont, jMont, div_eq_div_iff (sub_ne_zero.mpr hc) (sub_ne_zero.mpr hA), sub_eq_zero,
    mul_assoc, mul_assoc]
  exact mul_right_inj' h256

/-- A second coefficient of the same curve, with another point of order 2 at `(0, 0)`. -/
def c0 (t : F) : F := -2 * (t ^ 4 + 1) / (t ^ 4 - 1)

/-- The coefficient of the curve on which `t` is the abscissa of a point of order 4 whose
double is not `(0, 0)`. -/
def c1 (t : F) : F := -(t ^ 4 + 6 * t ^ 2 + 1) / (2 * t * (t ^ 2 + 1))

/-- The third coefficient; `i² = -1`. -/
def c2 (i t : F) : F := i * (t ^ 4 - 6 * t ^ 2 + 1) / (2 * t * (t ^ 2 - 1))

section
variable {i t : F}

/-- A curve is determined by the abscissa of a point of order 4. -/
theorem eq_c1_of_rel (h2 : (2 : F) ≠ 0) (ht0 : t ≠ 0) (ht2 : t ^ 2 + 1 ≠ 0) {A : F}
    (h : Isogeny4.Rel A t) : A = c1 t := by
  rw [c1, eq_div_iff (mul_ne_zero (mul_ne_zero h2 ht0) ht2)]
  rw [Isogeny4.Rel] at h; linear_combination h

private theorem t4_ne (ht1 : t ^ 2 ≠ 1) (ht2 : t ^ 2 + 1 ≠ 0) : t ^ 4 - 1 ≠ 0 := by
  rw [show t ^ 4 - 1 = (t ^ 2 - 1) * (t ^ 2 + 1) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr ht1) ht2

theorem c0_sq_ne (h2 : (2 : F) ≠ 0) (ht0 : t ≠ 0) (ht1 : t ^ 2 ≠ 1) (ht2 : t ^ 2 + 1 ≠ 0) :
    c0 t ^ 2 ≠ 4 := by
  have h4 := t4_ne ht1 ht2
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  intro h
  have : c0 t ^ 2 - 4 = 16 * t ^ 4 / (t ^ 4 - 1) ^ 2 := by rw [c0]; field_simp; ring
  rw [h, sub_self] at this
  exact div_ne_zero (mul_ne_zero h16 (pow_ne_zero _ ht0)) (pow_ne_zero _ h4) this.symm

theorem c1_sq_ne (h2 : (2 : F) ≠ 0) (ht0 : t ≠ 0) (ht1 : t ^ 2 ≠ 1) (ht2 : t ^ 2 + 1 ≠ 0) :
    c1 t ^ 2 ≠ 4 := by
  have hd : 2 * t * (t ^ 2 + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h2 ht0) ht2
  intro h
  have : c1 t ^ 2 - 4 = (t ^ 2 - 1) ^ 4 / (2 * t * (t ^ 2 + 1)) ^ 2 := by
    rw [c1]; field_simp; ring
  rw [h, sub_self] at this
  exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht1)) (pow_ne_zero _ hd) this.symm

theorem c2_sq (hi : i ^ 2 = -1) (t : F) :
    c2 i t ^ 2 = -((t ^ 4 - 6 * t ^ 2 + 1) / (2 * t * (t ^ 2 - 1))) ^ 2 := by
  rw [c2, mul_div_assoc, mul_pow, hi]; ring

theorem c2_sq_ne (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (ht0 : t ≠ 0) (ht1 : t ^ 2 ≠ 1)
    (ht2 : t ^ 2 + 1 ≠ 0) : c2 i t ^ 2 ≠ 4 := by
  have hd : 2 * t * (t ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero h2 ht0) (sub_ne_zero.mpr ht1)
  intro h
  have : c2 i t ^ 2 - 4 = -((t ^ 2 + 1) ^ 4 / (2 * t * (t ^ 2 - 1)) ^ 2) := by
    rw [c2_sq hi]; field_simp; ring
  rw [h, sub_self] at this
  exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ ht2) (pow_ne_zero _ hd)) this.symm

/-- **The six Montgomery coefficients.** For `c² ≠ 4`, the curve `E_c` has the `j`-invariant of
`E_{c1 t}` iff `c` is one of `± c0 t`, `± c1 t`, `± c2 i t`. -/
theorem jMont_eq_iff (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (ht0 : t ≠ 0) (ht1 : t ^ 2 ≠ 1)
    (ht2 : t ^ 2 + 1 ≠ 0) {c : F} (hc : c ^ 2 ≠ 4) :
    jMont c = jMont (c1 t) ↔
      c = c0 t ∨ c = -c0 t ∨ c = c1 t ∨ c = -c1 t ∨ c = c2 i t ∨ c = -c2 i t := by
  have h4 := t4_ne ht1 ht2
  have hd1 : 2 * t * (t ^ 2 + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h2 ht0) ht2
  have hd2 : 2 * t * (t ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero h2 ht0) (sub_ne_zero.mpr ht1)
  have ht1' : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hA := c1_sq_ne h2 ht0 ht1 ht2
  have hfac : (c ^ 2 - 3) ^ 3 * (c1 t ^ 2 - 4) - (c1 t ^ 2 - 3) ^ 3 * (c ^ 2 - 4) =
      (c1 t ^ 2 - 4) * ((c ^ 2 - c0 t ^ 2) * (c ^ 2 - c1 t ^ 2) * (c ^ 2 - c2 i t ^ 2)) := by
    rw [c2_sq hi, c0, c1]; field_simp; ring
  rw [jMont_eq_jMont_iff h2 hc hA, hfac, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hA),
    mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg,
    sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]
  tauto

end

end Montgomery
end MikeVerification.Math
