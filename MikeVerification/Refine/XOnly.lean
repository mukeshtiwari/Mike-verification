import MikeVerification.Impl.XOnly
import MikeVerification.Refine.Curve
import MikeVerification.Math.Isogeny4
import MikeVerification.Math.IsogenyChain
import MikeVerification.Math.Isogeny4Hom
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# Refinement: `x`-only doubling computes `x([2] Q)`

`Impl.XOnly.xdbl` is literally `Math.xdbl` (`xdbl_eq`). Combined with `Math.xdbl_spec`
and the curve refinement `Refine.Curve.ofPoint_dbl`, this gives that, over `𝔽_{p²}` and for a
point `Q = (x, y)` of order `≠ 1, 2` on `y² = x³ + A x² + x`, `xdbl` returns `(X' : Z')` with
`Z' ≠ 0` and `X' / Z'` the abscissa of `[2] Q` in Mathlib's group law (`xdbl_correct`);
iterating, `xdblIter n` computes `x([2ⁿ] Q)` as long as none of `Q, [2]Q, …, [2ⁿ⁻¹]Q` is
2-torsion (`xdblIter_correct`).

# Refinement: the 4-isogeny formulas of KeyGen

`Impl.XOnly.fourIsogenyCodomain` and `fourIsogenyEval` are literally the formulas of
`Math.Isogeny4` (`fourIsogenyCodomain_eq`, `fourIsogenyEval_eq`). `fourIsogeny_correct` states
what they compute, for a kernel generator `K` of order 4 with `[2]K ≠ (0, 0)` in Mathlib's group
`E_A(𝔽_{p²})`:

* the codomain constants `(A24 : C24)` are those of the elliptic curve `E_{A'}`, `A' = 4t⁴ - 2`,
  in the form `xdbl` expects;
* every point of `⟨K⟩` is sent to the point at infinity `(X' : 0)`;
* every point outside `⟨K⟩` is sent to the abscissa of a nonzero point of Mathlib's group
  `E_{A'}(𝔽_{p²})`.

`fourIsogeny_hom` adds that the map of abscissae is induced by a group homomorphism
`E_A(𝔽_{p²}) →+ E_{A'}(𝔽_{p²})` with kernel exactly `⟨K⟩` (`Math.Isogeny4Hom.iso4`): the
formulas compute an isogeny with kernel `⟨K⟩`, not just some map that respects the kernel.

`fourIsogeny_correct_of_ord` states the same with the hypothesis on `K` replaced by
`Math.Isogeny4.Ord A 2 t` on its abscissa, which is what `Refine.IsogenyChain` establishes for
every kernel of the chain of KeyGen.
-/

namespace MikeVerification.Refine.XOnly
open Impl Math Refine.Curve

variable {p : ℕ} [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))]

/-- The executable doubling is the mathematical one. -/
theorem xdbl_eq (Q : XOnly.KPt p) (A24 C24 : Impl.Fp2 p) :
    XOnly.xdbl Q A24 C24 = Math.xdbl Q.1 Q.2 A24 C24 := rfl

theorem two_ne_zero' : (2 : Impl.Fp2 p) ≠ 0 := fp2_two_ne_zero

/-- The executable Montgomery curve `y² = x³ + A x² + x` is Mathlib's `Mont A`. -/
theorem toW_montgomery (A : Impl.Fp2 p) : toW (Impl.Curve.montgomery A) = Mont A := rfl

/-- **`xdbl` is correct.** For `Q = (x, y)` on `y² = x³ + A x² + x` with `y ≠ 0` and
`(X : Z) = (x : 1)` up to scaling, `xdbl` returns `(X' : Z')` with `Z' ≠ 0` and `X' = x([2]Q) Z'`,
where `[2]Q` is computed in Mathlib's group `(Mont A).Point`. -/
theorem xdbl_correct {A x y X Z A24 C24 : Impl.Fp2 p}
    (h : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hZ : Z ≠ 0) (hX : X = x * Z) (hC : C24 ≠ 0) (hA : 4 * A24 = (A + 2) * C24) :
    (XOnly.xdbl (X, Z) A24 C24).2 ≠ 0 ∧
    (XOnly.xdbl (X, Z) A24 C24).1 =
      (ofPoint (2 • (Point.some x y h))).x * (XOnly.xdbl (X, Z) A24 C24).2 := by
  have hs := Math.xdbl_spec (A := A) (y := y) two_ne_zero' h.1 hy hZ hX hC hA
  have hneg : ¬(x = x ∧ y = (toW (Impl.Curve.montgomery A)).toAffine.negY x y) := by
    rintro ⟨-, hy'⟩
    simp only [Affine.negY, toW, W_a₁, W_a₃, zero_mul, sub_zero] at hy'
    have : (2 : Impl.Fp2 p) * y = 0 := by linear_combination hy'
    exact hy ((mul_eq_zero.mp this).resolve_left two_ne_zero')
  refine ⟨hs.1, ?_⟩
  rw [two_nsmul, Point.add_some hneg]
  exact hs.2

/-- `xdblIter n` computes `x([2ⁿ] Q)`, provided `[2ᵏ] Q` has `y ≠ 0` for all `k < n`. -/
theorem xdblIter_correct {A A24 C24 : Impl.Fp2 p} (hC : C24 ≠ 0)
    (hA : 4 * A24 = (A + 2) * C24) :
    ∀ (n : ℕ) (Q : (toW (Impl.Curve.montgomery A)).toAffine.Point) (X Z : Impl.Fp2 p),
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

/-! ### The 4-isogeny formulas -/

omit [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))] in
/-- The executable codomain formula is the mathematical one. -/
theorem fourIsogenyCodomain_eq (K : XOnly.KPt p) :
    XOnly.fourIsogenyCodomain K = Isogeny4.codomain K.1 K.2 := rfl

omit [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))] in
/-- The executable evaluation formula is the mathematical one. -/
theorem fourIsogenyEval_eq (c : Impl.Fp2 p × Impl.Fp2 p × Impl.Fp2 p) (Q : XOnly.KPt p) :
    XOnly.fourIsogenyEval c Q = Isogeny4.eval c Q.1 Q.2 := rfl

/-- `(X : Z)` is the abscissa of the point `Q` on the Kummer line: `Z = 0` at infinity,
`X / Z = x(Q)` otherwise. -/
def IsRep {A : Impl.Fp2 p} (Q : (toW (Impl.Curve.montgomery A)).toAffine.Point)
    (R : XOnly.KPt p) : Prop :=
  match Q with
  | .zero => R.2 = 0
  | .some x _ _ => R.2 ≠ 0 ∧ R.1 = x * R.2

private theorem some_congr {A x y y' : Impl.Fp2 p} (h : y = y')
    (hp : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular x y) :
    ∃ hp', Point.some x y hp = Point.some x y' hp' := by
  subst h; exact ⟨hp, rfl⟩

/-- **The 4-isogeny formulas are correct.** Let `K = (t, y₄)` be a point of `E_A(𝔽_{p²})` with
`[2]K = (α, 0)`, `α ≠ 0` (a point of order 4 whose double is not `(0, 0)`), represented by
`(X₄ : Z₄)`. Then the constants computed by `fourIsogenyCodomain` describe the elliptic curve
`E_{A'}`, `A' = 4t⁴ - 2`, and `fourIsogenyEval` maps `⟨K⟩` to the point at infinity and every
other point of `E_A` to (the abscissa of) a nonzero point of `E_{A'}`. -/
theorem fourIsogeny_correct {A t y4 α : Impl.Fp2 p}
    {hK : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular t y4}
    {hα : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular α 0} (hα0 : α ≠ 0)
    (h2K : (2 : ℕ) • Point.some t y4 hK = Point.some α 0 hα) {X4 Z4 : Impl.Fp2 p}
    (hZ4 : Z4 ≠ 0) (hX4 : X4 = t * Z4) :
    (XOnly.fourIsogenyCodomain (X4, Z4)).1.2 ≠ 0 ∧
    4 * (XOnly.fourIsogenyCodomain (X4, Z4)).1.1 =
      (Isogeny4.coeff t + 2) * (XOnly.fourIsogenyCodomain (X4, Z4)).1.2 ∧
    (toW (Impl.Curve.montgomery (Isogeny4.coeff t))).IsElliptic ∧
    (∀ (m : ℕ) (R : XOnly.KPt p), IsRep (m • Point.some t y4 hK) R →
      (XOnly.fourIsogenyEval (XOnly.fourIsogenyCodomain (X4, Z4)).2 R).2 = 0) ∧
    (∀ (Q : (toW (Impl.Curve.montgomery A)).toAffine.Point) (R : XOnly.KPt p), IsRep Q R →
      Q ∉ AddSubgroup.zmultiples (Point.some t y4 hK) →
      ∃ Q' : (toW (Impl.Curve.montgomery (Isogeny4.coeff t))).toAffine.Point, Q' ≠ 0 ∧
        IsRep Q' (XOnly.fourIsogenyEval (XOnly.fourIsogenyCodomain (X4, Z4)).2 R)) := by
  have h2 := two_ne_zero' (p := p)
  obtain ⟨hrel, hαt, hy4, ht, ht1, ht2⟩ := Isogeny4.rel_of_order_four h2 hα0 h2K
  have hell : (toW (Impl.Curve.montgomery (Isogeny4.coeff t))).IsElliptic :=
    Isogeny4.coeff_isElliptic h2 ht ht1 ht2
  have h4 : (4 : Impl.Fp2 p) ≠ 0 := by
    rw [show (4 : Impl.Fp2 p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set K := Point.some t y4 hK with hKdef
  -- `K` has order dividing 4
  have h4K : (4 : ℕ) • K = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_smul, h2K, two_nsmul]
    exact Point.add_of_Y_eq rfl (by simp [Affine.negY, toW])
  have hny : (toW (Impl.Curve.montgomery A)).toAffine.negY t y4 = -y4 := by
    simp [Affine.negY, toW]
  obtain ⟨hK', hnegK⟩ : ∃ hK', -K = Point.some t (-y4) hK' := by
    rw [hKdef, Point.neg_some]
    exact some_congr hny _
  refine ⟨?_, ?_, hell, ?_, ?_⟩
  · rw [fourIsogenyCodomain_eq, Isogeny4.codomain_eq]
    exact mul_ne_zero h4 (pow_ne_zero _ hZ4)
  · rw [fourIsogenyCodomain_eq, Isogeny4.codomain_eq, Isogeny4.coeff, hX4]
    ring
  · -- the kernel
    intro m R hR
    rw [fourIsogenyCodomain_eq, fourIsogenyEval_eq]
    have hm : m • K = (m % 4) • K := by
      conv_lhs => rw [← Nat.div_add_mod m 4, add_smul, mul_comm, mul_smul, h4K, nsmul_zero,
        zero_add]
    rw [hm] at hR
    have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases (m % 4)
    · rw [zero_nsmul] at hR
      have hR0 : R.2 = 0 := hR
      rw [hR0]; exact Isogeny4.eval_infinity _ _ _
    · rw [one_nsmul] at hR
      exact (Isogeny4.eval_snd_eq_zero_iff hZ4 hR.1 hX4 hR.2 h2).mpr (Or.inl rfl)
    · rw [h2K] at hR
      exact (Isogeny4.eval_snd_eq_zero_iff hZ4 hR.1 hX4 hR.2 h2).mpr
        (Or.inr (by linear_combination hαt))
    · have h3 : (3 : ℕ) • K = -K := by
        rw [eq_neg_iff_add_eq_zero, ← succ_nsmul]; exact h4K
      rw [h3, hnegK] at hR
      exact (Isogeny4.eval_snd_eq_zero_iff hZ4 hR.1 hX4 hR.2 h2).mpr (Or.inl rfl)
  · -- points outside the kernel
    intro Q R hR hQ
    rw [fourIsogenyCodomain_eq, fourIsogenyEval_eq]
    rcases Q with _ | ⟨x, y, hxy⟩
    · exact absurd (AddSubgroup.zero_mem _) hQ
    · obtain ⟨hZ, hX⟩ := hR
      have exy := (W_equation _ _ _ _).mp hxy.1
      have eK := (W_equation _ _ _ _).mp hK.1
      have eα := (W_equation _ _ _ _).mp hα.1
      have hd : Isogeny4.den t x ≠ 0 := by
        rw [Isogeny4.den]
        refine mul_ne_zero (fun h0 => hQ ?_) (pow_ne_zero _ (fun h0 => hQ ?_))
        · -- `x = α`, so `Q = [2]K`
          have hxα : x = α := by
            have : 2 * t * (x - α) = 0 := by linear_combination -h0 - hαt
            have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 ht)
            linear_combination this
          subst hxα
          have hy0 : y = 0 := by
            have : y ^ 2 = 0 := by rw [exy]; linear_combination -eα
            exact pow_eq_zero_iff (two_ne_zero) |>.mp this
          subst hy0
          rw [← h2K]
          exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples K) 2
        · -- `x = t`, so `Q = ±K`
          have hxt : x = t := by linear_combination h0
          subst hxt
          have : (y - y4) * (y + y4) = 0 := by linear_combination exy - eK
          rcases mul_eq_zero.mp this with h' | h'
          · have hy : y = y4 := by linear_combination h'
            subst hy
            exact AddSubgroup.mem_zmultiples K
          · have hy : y = -y4 := by linear_combination h'
            subst hy
            have := AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples K)
            rwa [hnegK] at this
      obtain ⟨hZ', hX'⟩ := Isogeny4.eval_eq_phi hZ4 hZ hX4 hX h2 hd
      have heq := Isogeny4.phi_equation (i := Impl.Fp2.i) (y4 := y4) (y := y)
        (by rw [sq]; exact Impl.Fp2.i_mul_i) hrel h2 ht ht2 hK.1 hy4 hxy.1 hd
      exact ⟨.some _ _ (equation_iff_nonsingular.mp heq), by simp, hZ', hX'⟩

/-- **The 4-isogeny formulas compute a homomorphism with kernel `⟨K⟩`.** Under the hypotheses of
`fourIsogeny_correct`, there is a group homomorphism `ψ : E_A(𝔽_{p²}) →+ E_{A'}(𝔽_{p²})`,
`A' = 4t⁴ - 2`, with kernel `⟨K⟩`, such that `fourIsogenyEval` sends a representative of `Q` to a
representative of `ψ Q`, for every point `Q`. -/
theorem fourIsogeny_hom {A t y4 α : Impl.Fp2 p}
    {hK : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular t y4}
    {hα : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular α 0} (hα0 : α ≠ 0)
    (h2K : (2 : ℕ) • Point.some t y4 hK = Point.some α 0 hα) {X4 Z4 : Impl.Fp2 p}
    (hZ4 : Z4 ≠ 0) (hX4 : X4 = t * Z4) :
    ∃ ψ : (toW (Impl.Curve.montgomery A)).toAffine.Point →+
        (toW (Impl.Curve.montgomery (Isogeny4.coeff t))).toAffine.Point,
      ψ.ker = AddSubgroup.zmultiples (Point.some t y4 hK) ∧
      ∀ (Q : (toW (Impl.Curve.montgomery A)).toAffine.Point) (R : XOnly.KPt p), IsRep Q R →
        IsRep (ψ Q) (XOnly.fourIsogenyEval (XOnly.fourIsogenyCodomain (X4, Z4)).2 R) := by
  have h2 := two_ne_zero' (p := p)
  obtain ⟨hrel, -, hy4, ht, ht1, ht2⟩ := Isogeny4.rel_of_order_four h2 hα0 h2K
  have eK : y4 ^ 2 = t ^ 3 + A * t ^ 2 + 1 * t := (W_equation _ _ _ _).mp hK.1
  have hi : Impl.Fp2.i (p := p) ^ 2 = -1 := by rw [sq]; exact Impl.Fp2.i_mul_i
  -- the scaling constant `s = t (t² - 1) / (2 i y₄)`, a square root of `-t (t² + 1)/2`
  have hd : Isogeny4Hom.Data A t (t * (t ^ 2 - 1) / (2 * Impl.Fp2.i * y4)) := by
    refine ⟨h2, ht, ht1, ht2, hrel, ?_⟩
    have hi0 : Impl.Fp2.i (p := p) ≠ 0 := fun h => by simp [h] at hi
    have hrel' : 2 * t * (t ^ 2 + 1) * A = -(t ^ 4 + 6 * t ^ 2 + 1) := hrel
    simp only [div_pow, mul_pow, hi]
    field_simp
    linear_combination 2 * (t ^ 2 + 1) * eK + t * hrel'
  refine ⟨Isogeny4Hom.iso4 hd, Isogeny4Hom.ker_iso4 hd hK, ?_⟩
  intro Q R hR
  rw [fourIsogenyCodomain_eq, fourIsogenyEval_eq]
  rcases Q with _ | ⟨x, y, hxy⟩
  · have hR0 : R.2 = 0 := hR
    change IsRep (Isogeny4Hom.iso4 hd 0) _
    rw [map_zero]
    show (Isogeny4.eval _ R.1 R.2).2 = 0
    rw [hR0]; exact Isogeny4.eval_infinity _ _ _
  · obtain ⟨hZ, hX⟩ := hR
    by_cases hden : Isogeny4.den t x = 0
    · erw [(Isogeny4Hom.iso4_eq_zero_iff hd hxy).mpr hden]
      show (Isogeny4.eval _ R.1 R.2).2 = 0
      refine (Isogeny4.eval_snd_eq_zero_iff hZ4 hZ hX4 hX h2).mpr ?_
      rw [Isogeny4.den, mul_eq_zero] at hden
      rcases hden with h | h
      · exact Or.inr (by linear_combination -h)
      · exact Or.inl (by linear_combination pow_eq_zero_iff two_ne_zero |>.mp h)
    · obtain ⟨Y, h', e⟩ := Isogeny4Hom.iso4_some hd hxy hden
      erw [e]
      exact Isogeny4.eval_eq_phi hZ4 hZ hX4 hX h2 hden

/-- `fourIsogeny_correct` for a kernel generator given by its abscissa: if `t` has order 4 in the
sense of `Math.Isogeny4.Ord` (every kernel of the chain of KeyGen does, by
`Math.Isogeny4.Ord.chain`), then any point `K = (t, y₄)` of `E_A(𝔽_{p²})` satisfies the
hypotheses of `fourIsogeny_correct`. -/
theorem fourIsogeny_correct_of_ord {A t y4 : Impl.Fp2 p}
    {hK : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular t y4} (ht : Isogeny4.Ord A 2 t)
    {X4 Z4 : Impl.Fp2 p} (hZ4 : Z4 ≠ 0) (hX4 : X4 = t * Z4) :
    (XOnly.fourIsogenyCodomain (X4, Z4)).1.2 ≠ 0 ∧
    4 * (XOnly.fourIsogenyCodomain (X4, Z4)).1.1 =
      (Isogeny4.coeff t + 2) * (XOnly.fourIsogenyCodomain (X4, Z4)).1.2 ∧
    (toW (Impl.Curve.montgomery (Isogeny4.coeff t))).IsElliptic ∧
    (∀ (m : ℕ) (R : XOnly.KPt p), IsRep (m • Point.some t y4 hK) R →
      (XOnly.fourIsogenyEval (XOnly.fourIsogenyCodomain (X4, Z4)).2 R).2 = 0) ∧
    (∀ (Q : (toW (Impl.Curve.montgomery A)).toAffine.Point) (R : XOnly.KPt p), IsRep Q R →
      Q ∉ AddSubgroup.zmultiples (Point.some t y4 hK) →
      ∃ Q' : (toW (Impl.Curve.montgomery (Isogeny4.coeff t))).toAffine.Point, Q' ≠ 0 ∧
        IsRep Q' (XOnly.fourIsogenyEval (XOnly.fourIsogenyCodomain (X4, Z4)).2 R)) := by
  obtain ⟨α, hα, hα0, h2K⟩ := ht.two_nsmul_eq (A := A) two_ne_zero' hK
  exact fourIsogeny_correct hα0 h2K hZ4 hX4

/-- `fourIsogeny_hom` for a kernel generator given by its abscissa (`Math.Isogeny4.Ord A 2 t`),
as established for every step of the chain of KeyGen. -/
theorem fourIsogeny_hom_of_ord {A t y4 : Impl.Fp2 p}
    {hK : (toW (Impl.Curve.montgomery A)).toAffine.Nonsingular t y4} (ht : Isogeny4.Ord A 2 t)
    {X4 Z4 : Impl.Fp2 p} (hZ4 : Z4 ≠ 0) (hX4 : X4 = t * Z4) :
    ∃ ψ : (toW (Impl.Curve.montgomery A)).toAffine.Point →+
        (toW (Impl.Curve.montgomery (Isogeny4.coeff t))).toAffine.Point,
      ψ.ker = AddSubgroup.zmultiples (Point.some t y4 hK) ∧
      ∀ (Q : (toW (Impl.Curve.montgomery A)).toAffine.Point) (R : XOnly.KPt p), IsRep Q R →
        IsRep (ψ Q) (XOnly.fourIsogenyEval (XOnly.fourIsogenyCodomain (X4, Z4)).2 R) := by
  obtain ⟨α, hα, hα0, h2K⟩ := ht.two_nsmul_eq (A := A) two_ne_zero' hK
  exact fourIsogeny_hom hα0 h2K hZ4 hX4

end MikeVerification.Refine.XOnly
