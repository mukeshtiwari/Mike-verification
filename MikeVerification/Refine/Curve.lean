import MikeVerification.Impl.Curve
import MikeVerification.Math.Curves
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# Refinement: executable curve arithmetic is Mathlib's group law

Over any field `K` (in particular `K = Impl.Fp2 P.p`, a field for `P : Params`), the map
`ofPoint` from Mathlib's nonsingular points of `y² = x³ + a₂ x² + a₄ x` to the executable
`Impl.Pt K` is injective, lands in the points satisfying the curve equation (onto them if the
curve is elliptic), and transports `+`, `-`, `[2]`, `[n]` to `Impl.Curve.add`, `neg`, `dbl`,
`smul`. So every computation on points in `Impl` (Algorithm 1's kernel `P₀ + [x]Q₀`, Algorithm 2's
torsion basis and kernel points) is a computation in the elliptic-curve group.
-/

namespace MikeVerification.Refine.Curve
open Impl Math

variable {K : Type*} [Field K]

/-- The Mathlib Weierstrass curve of an executable curve. -/
def toW (E : Impl.Curve K) : WeierstrassCurve K := W E.a₂ E.a₄

variable {E : Impl.Curve K}

/-- Mathlib point ↦ executable point. -/
def ofPoint : (toW E).toAffine.Point → Impl.Pt K
  | .zero => .zero
  | .some x y _ => .some x y

@[simp] theorem ofPoint_zero : ofPoint (0 : (toW E).toAffine.Point) = .zero := rfl
@[simp] theorem ofPoint_some {x y : K} (h : (toW E).toAffine.Nonsingular x y) :
    ofPoint (.some x y h) = .some x y := rfl

theorem ofPoint_injective : Function.Injective (ofPoint (E := E)) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ <;> simp_all [ofPoint]

theorem rhs_eq (x : K) : E.rhs x = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x := rfl

/-- Images of `ofPoint` satisfy the curve equation. -/
theorem onCurve_ofPoint (P : (toW E).toAffine.Point) : E.onCurve (ofPoint P) := by
  rcases P with _ | ⟨x, y, h⟩
  · trivial
  · have := (W_equation _ _ x y).mp h.1
    simpa [Impl.Curve.onCurve, ofPoint, rhs_eq] using this

/-- On an elliptic curve every point satisfying the equation is in the image of `ofPoint`. -/
theorem exists_ofPoint [(toW E).IsElliptic] {P : Impl.Pt K} (h : E.onCurve P) :
    ∃ Q, ofPoint (E := E) Q = P := by
  rcases P with _ | ⟨x, y⟩
  · exact ⟨0, rfl⟩
  · have he : (toW E).toAffine.Equation x y := by
      rw [toW, W_equation]; simpa [Impl.Curve.onCurve, rhs_eq] using h
    exact ⟨.some x y (equation_iff_nonsingular.mp he), rfl⟩

variable [DecidableEq K]

theorem slope_eq (x₁ x₂ y₁ y₂ : K) :
    E.slope x₁ x₂ y₁ y₂ = (toW E).toAffine.slope x₁ x₂ y₁ y₂ := by
  simp only [Impl.Curve.slope, Affine.slope, Affine.negY, toW, W_a₁, W_a₂, W_a₃, W_a₄, zero_mul,
    sub_zero, div_eq_mul_inv]

omit [DecidableEq K] in
theorem addX_eq (x₁ x₂ ℓ : K) : E.addX x₁ x₂ ℓ = (toW E).toAffine.addX x₁ x₂ ℓ := by
  simp [Impl.Curve.addX, Affine.addX, toW]

omit [DecidableEq K] in
theorem addY_eq (x₁ x₂ y₁ ℓ : K) : E.addY x₁ x₂ y₁ ℓ = (toW E).toAffine.addY x₁ x₂ y₁ ℓ := by
  simp [Impl.Curve.addY, Affine.addY, Affine.negAddY, Affine.negY, addX_eq, toW]

/-- **Addition is Mathlib's.** -/
theorem ofPoint_add (P Q : (toW E).toAffine.Point) :
    ofPoint (P + Q) = E.add (ofPoint P) (ofPoint Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  · have hneg : (toW E).toAffine.negY x₂ y₂ = -y₂ := by simp [Affine.negY, toW]
    by_cases hxy : x₁ = x₂ ∧ y₁ = (toW E).toAffine.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      rw [hneg] at hxy
      simp [Impl.Curve.add, hxy]
    · rw [Point.add_some hxy]
      rw [hneg] at hxy
      simp [Impl.Curve.add, hxy, slope_eq, addX_eq, addY_eq]

omit [DecidableEq K] in
theorem ofPoint_neg (P : (toW E).toAffine.Point) : ofPoint (-P) = (ofPoint P).neg := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [Point.neg_some]; simp [ofPoint, Impl.Pt.neg, Affine.negY, toW]

theorem ofPoint_sub (P Q : (toW E).toAffine.Point) :
    ofPoint (P - Q) = E.sub (ofPoint P) (ofPoint Q) := by
  rw [sub_eq_add_neg, ofPoint_add, ofPoint_neg]; rfl

theorem ofPoint_dbl (P : (toW E).toAffine.Point) : ofPoint (2 • P) = E.dbl (ofPoint P) := by
  rw [two_nsmul, ofPoint_add]; rfl

/-- **Scalar multiplication is Mathlib's.** -/
theorem ofPoint_nsmul (n : ℕ) (P : (toW E).toAffine.Point) :
    ofPoint (n • P) = E.smul n (ofPoint P) := by
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    rw [Impl.Curve.smul]
    split_ifs with h0 hodd
    · subst h0; simp
    · rw [← ofPoint_dbl, ← ih (n / 2) (by omega), ← ofPoint_add, smul_smul, ← succ_nsmul]
      congr 2; omega
    · dsimp only
      rw [← ofPoint_dbl, ← ih (n / 2) (by omega), smul_smul]
      congr 2; omega

theorem ofPoint_dblIter (k : ℕ) (P : (toW E).toAffine.Point) :
    ofPoint ((2 ^ k) • P) = E.dblIter k (ofPoint P) := by
  induction k generalizing P with
  | zero => simp [Impl.Curve.dblIter]
  | succ k ih =>
    rw [Impl.Curve.dblIter, ← ofPoint_dbl, ← ih, smul_smul, ← pow_succ]

section Fp2
variable {p : ℕ} [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))]

/-- `2 ≠ 0` in `𝔽_{p²}`: `-1` is a square in characteristic two. -/
theorem fp2_two_ne_zero : (2 : Impl.Fp2 p) ≠ 0 := by
  intro h
  apply (Fact.out : ¬ IsSquare (-1 : ZMod p))
  have h2 : (2 : ZMod p) = 0 := by
    have := congrArg Impl.Fp2.re h
    rwa [Impl.Fp2.re_ofNat] at this
  exact ⟨1, by linear_combination -h2⟩

end Fp2

end MikeVerification.Refine.Curve
