import MikeVerification.Impl.XOnly
import MikeVerification.Refine.Curve
import MikeVerification.Math.Fp2
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# Refinement: `x`-only doubling computes `x([2] Q)`

`Impl.XOnly.xdbl` is literally `Math.xdbl` (`xdbl_eq`). Combined with `Math.xdbl_spec`
and the curve refinement `Refine.Curve.ofPoint_dbl`, this gives that, over `𝔽_{p²}` and for a
point `Q = (x, y)` of order `≠ 1, 2` on `y² = x³ + A x² + x`, `xdbl` returns `(X' : Z')` with
`Z' ≠ 0` and `X' / Z'` the abscissa of `[2] Q` in Mathlib's group law (`xdbl_correct`);
iterating, `xdblIter n` computes `x([2ⁿ] Q)` as long as none of `Q, [2]Q, …, [2ⁿ⁻¹]Q` is
2-torsion (`xdblIter_correct`).
-/

namespace MikeVerification.Refine.XOnly
open Impl Math Refine.Curve

variable {P : Params}

/-- The executable doubling is the mathematical one. -/
theorem xdbl_eq (Q : XOnly.KPt P.p) (A24 C24 : Impl.Fp2 P.p) :
    XOnly.xdbl Q A24 C24 = Math.xdbl Q.1 Q.2 A24 C24 := rfl

theorem two_ne_zero' : (2 : Impl.Fp2 P.p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod P.p) = 0 := by
    have := congrArg Impl.Fp2.re h
    rw [Impl.Fp2.re_ofNat] at this
    exact_mod_cast this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  have := P.seven_le_p
  omega

/-- The executable Montgomery curve `y² = x³ + A x² + x` is Mathlib's `Mont A`. -/
theorem toW_montgomery (A : Impl.Fp2 P.p) : toW (Impl.Curve.montgomery A) = Mont A := rfl

/-- **`xdbl` is correct.** For `Q = (x, y)` on `y² = x³ + A x² + x` with `y ≠ 0` and
`(X : Z) = (x : 1)` up to scaling, `xdbl` returns `(X' : Z')` with `Z' ≠ 0` and `X' = x([2]Q) Z'`,
where `[2]Q` is computed in Mathlib's group `(Mont A).Point`. -/
theorem xdbl_correct {A x y X Z A24 C24 : Impl.Fp2 P.p}
    (h : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hZ : Z ≠ 0) (hX : X = x * Z) (hC : C24 ≠ 0) (hA : 4 * A24 = (A + 2) * C24) :
    (XOnly.xdbl (X, Z) A24 C24).2 ≠ 0 ∧
    (XOnly.xdbl (X, Z) A24 C24).1 =
      (ofPoint (2 • (Point.some x y h))).x * (XOnly.xdbl (X, Z) A24 C24).2 := by
  have hs := Math.xdbl_spec (A := A) (y := y) two_ne_zero' h.1 hy hZ hX hC hA
  have hneg : ¬(x = x ∧ y = (toW (Impl.Curve.montgomery A)).toAffine.negY x y) := by
    rintro ⟨-, hy'⟩
    simp only [Affine.negY, toW, W_a₁, W_a₃, zero_mul, sub_zero] at hy'
    have : (2 : Impl.Fp2 P.p) * y = 0 := by linear_combination hy'
    exact hy ((mul_eq_zero.mp this).resolve_left two_ne_zero')
  refine ⟨hs.1, ?_⟩
  rw [two_nsmul, Point.add_some hneg]
  exact hs.2

/-- `xdblIter n` computes `x([2ⁿ] Q)`, provided `[2ᵏ] Q` has `y ≠ 0` for all `k < n`. -/
theorem xdblIter_correct {A A24 C24 : Impl.Fp2 P.p} (hC : C24 ≠ 0)
    (hA : 4 * A24 = (A + 2) * C24) :
    ∀ (n : ℕ) (Q : (toW (Impl.Curve.montgomery A)).toAffine.Point) (X Z : Impl.Fp2 P.p),
      (∀ k < n, ∃ x y h, (2 ^ k) • Q = Point.some x y h ∧ y ≠ 0) →
      Z ≠ 0 → X = (ofPoint Q).x * Z →
      (XOnly.xdblIter A24 C24 n (X, Z)).2 ≠ 0 ∧
      (XOnly.xdblIter A24 C24 n (X, Z)).1 =
        (ofPoint ((2 ^ n) • Q)).x * (XOnly.xdblIter A24 C24 n (X, Z)).2
  | 0, Q, X, Z, _, hZ, hX => by simpa [XOnly.xdblIter] using ⟨hZ, hX⟩
  | n + 1, Q, X, Z, hk, hZ, hX => by
    obtain ⟨x, y, h, hQ, hy⟩ := hk 0 (by omega)
    simp only [pow_zero, one_smul] at hQ
    subst hQ
    have h1 := xdbl_correct h hy hZ hX hC hA
    have := xdblIter_correct hC hA n (2 • Point.some x y h) _ _
      (fun k hk' => by
        obtain ⟨x', y', h', e, hy'⟩ := hk (k + 1) (by omega)
        exact ⟨x', y', h', by rw [smul_smul, ← pow_succ]; exact e, hy'⟩)
      h1.1 h1.2
    rw [smul_smul, ← pow_succ] at this
    exact this

end MikeVerification.Refine.XOnly
