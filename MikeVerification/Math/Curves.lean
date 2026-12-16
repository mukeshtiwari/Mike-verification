import Mathlib
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# The curves of MIKE as Mathlib Weierstrass curves

* `W a₂ a₄ : y² = x³ + a₂ x² + a₄ x`; its discriminant is `16 a₄² (a₂² - 4 a₄)`.
* `E₀' : y² = x³ - x` (*Notations*, p. 8): elliptic in odd characteristic, `j = 1728`, with the
  automorphism `[i] : (x, y) ↦ (-x, i y)` when `i² = -1`.
* Montgomery curves `y² = x³ + A x² + x` (§4.1), elliptic iff `A² ≠ 4`.
* The isomorphism `E₀' → E_{M,0}`, `(x, y) ↦ ((x + 1) s, y s u)` with `2 s² = 1`, `u² = s`,
  `A = -3 s`, used by `Setup` (`mike_py`'s `_precompute_starting_curve_data`).
* `x`-only doubling: `xdbl` computes `x([2]P)` from `x(P)` in projective coordinates
  (`xdbl_spec`), in terms of Mathlib's `addX`/`slope`.
-/

namespace MikeVerification.Math
variable {F : Type*} [Field F]

/-- `y² = x³ + a₂ x² + a₄ x`. -/
def W (a₂ a₄ : F) : WeierstrassCurve F := ⟨0, a₂, 0, a₄, 0⟩

@[simp] theorem W_a₁ (a₂ a₄ : F) : (W a₂ a₄).a₁ = 0 := rfl
@[simp] theorem W_a₂ (a₂ a₄ : F) : (W a₂ a₄).a₂ = a₂ := rfl
@[simp] theorem W_a₃ (a₂ a₄ : F) : (W a₂ a₄).a₃ = 0 := rfl
@[simp] theorem W_a₄ (a₂ a₄ : F) : (W a₂ a₄).a₄ = a₄ := rfl
@[simp] theorem W_a₆ (a₂ a₄ : F) : (W a₂ a₄).a₆ = 0 := rfl

theorem W_Δ (a₂ a₄ : F) : (W a₂ a₄).Δ = 16 * a₄ ^ 2 * (a₂ ^ 2 - 4 * a₄) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem W_equation (a₂ a₄ x y : F) :
    (W a₂ a₄).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x := by
  rw [Affine.equation_iff]; simp

/-- `W a₂ a₄` is elliptic iff `2 ≠ 0`, `a₄ ≠ 0` and `a₂² ≠ 4 a₄`. -/
theorem W_isElliptic_iff (a₂ a₄ : F) :
    (W a₂ a₄).IsElliptic ↔ (2 : F) ≠ 0 ∧ a₄ ≠ 0 ∧ a₂ ^ 2 ≠ 4 * a₄ := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, W_Δ]
  have h16 : (16 : F) = 2 ^ 4 := by norm_num
  rw [h16]
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
    sub_eq_zero, not_or]
  tauto

/-! ### `E₀' : y² = x³ - x` -/

/-- `E₀' : y² = x³ - x`. -/
abbrev E₀ (F : Type*) [Field F] : WeierstrassCurve F := W 0 (-1)

theorem E₀_Δ : (E₀ F).Δ = 64 := by rw [W_Δ]; ring

theorem E₀_isElliptic (h2 : (2 : F) ≠ 0) : (E₀ F).IsElliptic :=
  (W_isElliptic_iff _ _).mpr ⟨h2, by simp, by
    intro h; apply h2
    have : (2 : F) * 2 = 0 := by linear_combination h
    exact mul_self_eq_zero.mp this⟩

/-- `c₄(E₀') = 48`, so `j(E₀') = 48³ / 64 = 1728`. -/
theorem E₀_c₄ : (E₀ F).c₄ = 48 := by
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

theorem E₀_j (h2 : (2 : F) ≠ 0) :
    let _ := E₀_isElliptic h2
    (E₀ F).j = 1728 := by
  let _ := E₀_isElliptic h2
  have h64 : (64 : F) ≠ 0 := by
    have : (64 : F) = 2 ^ 6 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', E₀_Δ, E₀_c₄]
  field_simp
  norm_num

/-- The automorphism `[i] : (x, y) ↦ (-x, i y)` of `E₀'`, when `i² = -1`. -/
theorem E₀_equation_i {i x y : F} (hi : i ^ 2 = -1) (h : (E₀ F).toAffine.Equation x y) :
    (E₀ F).toAffine.Equation (-x) (i * y) := by
  rw [W_equation] at *
  linear_combination y ^ 2 * hi - h

/-! ### Montgomery curves -/

/-- The Montgomery curve `y² = x³ + A x² + x`. -/
abbrev Mont (A : F) : WeierstrassCurve F := W A 1

theorem Mont_isElliptic_iff (A : F) :
    (Mont A).IsElliptic ↔ (2 : F) ≠ 0 ∧ A ^ 2 ≠ 4 := by
  rw [W_isElliptic_iff]; simp

/-- **Setup.** `(x, y) ↦ ((x + 1) s, y s u)` maps `E₀'` to the Montgomery curve with
`A = -3 s`, provided `2 s² = 1` and `u² = s`. It sends the 2-torsion point `(-1, 0)` to
`(0, 0)`, so that `Q₀` lies above `(0, 0)` as Algorithm 8 requires. -/
theorem setup_iso {s u x y : F} (hs : 2 * s ^ 2 = 1) (hu : u ^ 2 = s)
    (h : (E₀ F).toAffine.Equation x y) :
    (Mont (-3 * s)).toAffine.Equation ((x + 1) * s) (y * (s * u)) := by
  rw [W_equation] at *
  linear_combination (s ^ 2 * u ^ 2) * h + s ^ 2 * (x ^ 3 - x) * hu + (x + 1) * s * hs

/-- The image curve is elliptic: `(-3 s)² = 9/2 ≠ 4`. -/
theorem setup_isElliptic {s : F} (h2 : (2 : F) ≠ 0) (hs : 2 * s ^ 2 = 1) :
    (Mont (-3 * s)).IsElliptic := by
  rw [Mont_isElliptic_iff]
  refine ⟨h2, fun h => ?_⟩
  have : (9 : F) = 8 := by linear_combination 2 * h - 9 * hs
  have h1 : (1 : F) = 0 := by linear_combination this
  exact one_ne_zero h1

/-! ### `x`-only doubling -/

/-- Montgomery `xDBL` with projective constant `(A24 : C24) = (A + 2 : 4)`. -/
def xdbl (X Z A24 C24 : F) : F × F :=
  let t0 := (X + Z) * (X + Z)
  let t1 := (X - Z) * (X - Z)
  let t2 := t0 - t1
  let t1 := t1 * C24
  (t0 * t1, (t2 * A24 + t1) * t2)

/-- `xdbl` is correct: if `(x, y)` is a point of order `≠ 1, 2` on `y² = x³ + A x² + x` and
`X/Z = x`, then `xdbl` returns a representative of `x([2](x, y))`, computed with Mathlib's
tangent slope and `addX`. -/
theorem xdbl_spec [DecidableEq F] {A x y X Z A24 C24 : F} (h2 : (2 : F) ≠ 0)
    (h : (Mont A).toAffine.Equation x y) (hy : y ≠ 0) (hZ : Z ≠ 0) (hX : X = x * Z)
    (hC : C24 ≠ 0) (hA : 4 * A24 = (A + 2) * C24) :
    (xdbl X Z A24 C24).2 ≠ 0 ∧
    (xdbl X Z A24 C24).1 =
      (Mont A).toAffine.addX x x ((Mont A).toAffine.slope x x y y) * (xdbl X Z A24 C24).2 := by
  rw [W_equation] at h
  have hneg : y ≠ (Mont A).toAffine.negY x y := by
    simp only [Affine.negY, W_a₁, W_a₃, zero_mul, sub_zero]
    intro h'; apply hy
    have : 2 * y = 0 := by linear_combination h'
    exact (mul_eq_zero.mp this).resolve_left h2
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hZ' : (xdbl X Z A24 C24).2 = 4 * C24 * Z ^ 4 * y ^ 2 := by
    simp only [xdbl]; subst hX
    linear_combination (4 * x ^ 2 * Z ^ 4) * hA - 4 * C24 * Z ^ 4 * h
  have hX' : (xdbl X Z A24 C24).1 = C24 * Z ^ 4 * (x ^ 2 - 1) ^ 2 := by
    simp only [xdbl]; subst hX; ring
  refine ⟨?_, ?_⟩
  · rw [hZ']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hC) (pow_ne_zero _ hZ)) (pow_ne_zero _ hy)
  · rw [hX', hZ', Affine.slope_of_Y_ne rfl hneg]
    simp only [Affine.addX, Affine.negY, W_a₁, W_a₂, W_a₃, W_a₄, zero_mul, sub_zero, add_zero]
    set d := y - -y with hd
    have hd0 : d ≠ 0 := by
      rw [hd, sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hy
    set N := 3 * x ^ 2 + 2 * A * x + 1 with hN
    set ℓ := N / d with hℓ
    have hl : ℓ ^ 2 * d ^ 2 = N ^ 2 := by rw [hℓ]; field_simp
    have hd2 : d ^ 2 = 4 * y ^ 2 := by rw [hd]; ring
    linear_combination (-(C24 * Z ^ 4)) * hl + (C24 * Z ^ 4 * ℓ ^ 2) * hd2 +
      (4 * C24 * Z ^ 4 * (A + 2 * x)) * h

end MikeVerification.Math
