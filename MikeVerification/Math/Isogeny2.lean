import MikeVerification.Math.Curves
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# Group homomorphisms between curves `y² = x³ + a x² + b x`

Mathlib's group law on `E(F)` is defined by the chord-and-tangent formulas, and Mathlib has no
point-level isomorphisms or isogenies between Weierstrass curves. This file builds the ones the
4-isogeny of KeyGen is made of, as additive homomorphisms `(W a b).Point →+ (W a' b').Point`:

* `translate`: `(x, y) ↦ (x - r, y)` for a root `r` of `x³ + a x² + b x`, which moves the
  point of order 2 `(r, 0)` to `(0, 0)`;
* `scale`: `(x, y) ↦ (v² x, v³ y)`;
* `velu`: the 2-isogeny with kernel `{0, (0, 0)}` [Silverman, III.4.5],
  `(x, y) ↦ (y²/x², y (b - x²)/x²)`, from `y² = x³ + a x² + b x` to
  `y² = x³ - 2a x² + (a² - 4b) x`.

All three are proved additive by one criterion (`homOfTriples`): a map that fixes `0` and
commutes with negation is additive as soon as it sends three nonzero points summing to zero to
three points summing to zero. On these curves three nonzero points sum to zero exactly when they
lie on a line `y = l x + n`, counted with multiplicity: their abscissae are the roots of
`x³ + (a - l²) x² + (b - 2 l n) x - n²` (`OnLine`; `onLine_of_add_add_eq_zero` and
`add_add_eq_zero_of_onLine`). So each map only has to send lines to lines, which reduces to
identities between the symmetric functions of the three abscissae.

`Math.Isogeny4Hom` composes these maps into the 4-isogeny of Costello–Hisil.
-/

namespace MikeVerification.Math
namespace Isogeny2

/-! ### A criterion for additivity -/

section Group
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A map that fixes `0`, commutes with negation and sends three nonzero elements with sum zero
to three elements with sum zero is an additive homomorphism. -/
def homOfTriples (ψ : G → H) (h0 : ψ 0 = 0) (hneg : ∀ P, ψ (-P) = -ψ P)
    (h3 : ∀ P Q R, P ≠ 0 → Q ≠ 0 → R ≠ 0 → P + Q + R = 0 → ψ P + ψ Q + ψ R = 0) : G →+ H where
  toFun := ψ
  map_zero' := h0
  map_add' P Q := by
    by_cases hP : P = 0
    · simp [hP, h0]
    by_cases hQ : Q = 0
    · simp [hQ, h0]
    by_cases hPQ : P + Q = 0
    · obtain rfl : -P = Q := neg_eq_of_add_eq_zero_right hPQ
      rw [hPQ, h0, hneg, add_neg_cancel]
    · have h := h3 P Q (-(P + Q)) hP hQ (neg_ne_zero.mpr hPQ) (by abel)
      rw [hneg] at h
      exact (add_neg_eq_zero.mp h).symm

@[simp] theorem homOfTriples_apply (ψ : G → H) (h0 hneg h3) (P : G) :
    homOfTriples ψ h0 hneg h3 P = ψ P := rfl

end Group

variable {F : Type*} [Field F]

theorem some_congr {W : WeierstrassCurve F} {x y x' y' : F} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

theorem negY_W (a b x y : F) : (W a b).toAffine.negY x y = -y := by
  simp [Affine.negY]


/-! ### Three points on a line -/

/-- `x₁, x₂, x₃` are the roots, with multiplicity, of the cubic
`x³ + a x² + b x - (l x + n)²` cut out on `y² = x³ + a x² + b x` by the line `y = l x + n`. -/
structure OnLine (a b l n x₁ x₂ x₃ : F) : Prop where
  e1 : x₁ + x₂ + x₃ = l ^ 2 - a
  e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * l * n
  e3 : x₁ * x₂ * x₃ = n ^ 2

/-- A point on the curve and on the line is a root of the cubic. -/
theorem cubic_of_line {a b l n x y : F} (h : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x)
    (hy : y = l * x + n) : x ^ 3 + (a - l ^ 2) * x ^ 2 + (b - 2 * l * n) * x - n ^ 2 = 0 := by
  linear_combination -h + (y + l * x + n) * hy

/-- The relations between roots and coefficients, from two distinct roots and the sum. -/
theorem onLine_of_roots {a b l n x₁ x₂ x₃ : F}
    (h₁ : x₁ ^ 3 + (a - l ^ 2) * x₁ ^ 2 + (b - 2 * l * n) * x₁ - n ^ 2 = 0)
    (h₂ : x₂ ^ 3 + (a - l ^ 2) * x₂ ^ 2 + (b - 2 * l * n) * x₂ - n ^ 2 = 0)
    (he1 : x₁ + x₂ + x₃ = l ^ 2 - a) (hx : x₁ ≠ x₂) : OnLine a b l n x₁ x₂ x₃ := by
  have he2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * l * n := by
    have : (x₁ - x₂) * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃ - (b - 2 * l * n)) = 0 := by
      linear_combination -h₁ + h₂ + (x₁ ^ 2 - x₂ ^ 2) * he1
    have := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hx)
    linear_combination this
  refine ⟨he1, he2, ?_⟩
  linear_combination h₁ - (x₁ ^ 2) * he1 + x₁ * he2

/-- The relations between roots and coefficients, from a double root and the sum. -/
theorem onLine_of_double {a b l n x₁ x₃ : F}
    (h₁ : x₁ ^ 3 + (a - l ^ 2) * x₁ ^ 2 + (b - 2 * l * n) * x₁ - n ^ 2 = 0)
    (hd : 3 * x₁ ^ 2 + 2 * (a - l ^ 2) * x₁ + (b - 2 * l * n) = 0)
    (he1 : x₁ + x₁ + x₃ = l ^ 2 - a) : OnLine a b l n x₁ x₁ x₃ := by
  have he2 : x₁ * x₁ + x₁ * x₃ + x₁ * x₃ = b - 2 * l * n := by
    linear_combination -hd + (2 * x₁) * he1
  refine ⟨he1, he2, ?_⟩
  linear_combination h₁ - (x₁ ^ 2) * he1 + x₁ * he2

section Line
variable [DecidableEq F] {a b : F}

/-- **Three nonzero points with sum zero lie on a line.** -/
theorem onLine_of_add_add_eq_zero (h2 : (2 : F) ≠ 0) {x₁ x₂ x₃ y₁ y₂ y₃ : F}
    {h₁ : (W a b).toAffine.Nonsingular x₁ y₁} {h₂ : (W a b).toAffine.Nonsingular x₂ y₂}
    {h₃ : (W a b).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ l n, y₁ = l * x₁ + n ∧ y₂ = l * x₂ + n ∧ y₃ = l * x₃ + n ∧ OnLine a b l n x₁ x₂ x₃ := by
  have q₁ := (W_equation _ _ _ _).mp h₁.1
  have q₂ := (W_equation _ _ _ _).mp h₂.1
  have q₃ := (W_equation _ _ _ _).mp h₃.1
  have h12 := eq_neg_of_add_eq_zero_left h
  by_cases hc : x₁ = x₂ ∧ y₁ = (W a b).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hc.1 hc.2, Point.neg_some] at h12
    exact absurd h12 (by simp)
  rw [Point.add_some hc, Point.neg_some, Point.some.injEq] at h12
  obtain ⟨hX, hY⟩ := h12
  set L := (W a b).toAffine.slope x₁ x₂ y₁ y₂ with hL
  simp only [Affine.addX, Affine.addY, Affine.negAddY, negY_W, W_a₁, W_a₂, zero_mul,
    add_zero] at hX hY
  have hy₃ : y₃ = L * x₃ + (y₁ - L * x₁) := by rw [← hX]; linear_combination hY
  have he1 : x₁ + x₂ + x₃ = L ^ 2 - a := by rw [← hX]; ring
  have c₁ := cubic_of_line q₁ (show y₁ = L * x₁ + (y₁ - L * x₁) by ring)
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₂ = y₁ := by
      have : (y₂ - y₁) * (y₂ + y₁) = 0 := by linear_combination q₂ - q₁
      rcases mul_eq_zero.mp this with h' | h'
      · linear_combination h'
      · exact absurd ⟨rfl, by rw [negY_W]; linear_combination h'⟩ hc
    subst hy
    have hy0 : y₂ ≠ (W a b).toAffine.negY x₁ y₂ := fun h' => hc ⟨rfl, h'⟩
    have hy0' : y₂ ≠ 0 := by
      intro h0; apply hy0; rw [h0, negY_W, neg_zero]
    have h2y : y₂ - -y₂ ≠ 0 := by
      rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hy0'
    have hs : L * (2 * y₂) = 3 * x₁ ^ 2 + 2 * a * x₁ + b := by
      rw [hL, Affine.slope_of_Y_ne rfl hy0]
      simp only [W_a₁, W_a₂, W_a₄, zero_mul, sub_zero, negY_W]
      rw [div_mul_eq_mul_div, div_eq_iff h2y]
      ring
    refine ⟨L, y₂ - L * x₁, by ring, by ring, hy₃, onLine_of_double c₁ ?_ he1⟩
    linear_combination -hs
  · have hs : L * (x₁ - x₂) = y₁ - y₂ := by
      rw [hL, Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    have hy₂ : y₂ = L * x₂ + (y₁ - L * x₁) := by linear_combination hs
    exact ⟨L, y₁ - L * x₁, by ring, hy₂, hy₃,
      onLine_of_roots c₁ (cubic_of_line q₂ hy₂) he1 hx⟩

/-- **Three points on a line have sum zero.** -/
theorem add_add_eq_zero_of_onLine (h2 : (2 : F) ≠ 0) {l n x₁ x₂ x₃ y₁ y₂ y₃ : F}
    {h₁ : (W a b).toAffine.Nonsingular x₁ y₁} {h₂ : (W a b).toAffine.Nonsingular x₂ y₂}
    {h₃ : (W a b).toAffine.Nonsingular x₃ y₃} (hy₁ : y₁ = l * x₁ + n) (hy₂ : y₂ = l * x₂ + n)
    (hy₃ : y₃ = l * x₃ + n) (hl : OnLine a b l n x₁ x₂ x₃) :
    Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0 := by
  have q₁ := (W_equation _ _ _ _).mp h₁.1
  -- the slope through the first two points is `l`, and they are not opposite
  obtain ⟨hc, hs⟩ : ¬(x₁ = x₂ ∧ y₁ = (W a b).toAffine.negY x₂ y₂) ∧
      (W a b).toAffine.slope x₁ x₂ y₁ y₂ = l := by
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ = y₂ := by rw [hy₁, hy₂]
      subst hy
      have hd : 3 * x₁ ^ 2 + 2 * a * x₁ + b = 2 * l * y₁ := by
        linear_combination 2 * x₁ * hl.e1 - hl.e2 - 2 * l * hy₁
      have hy0 : y₁ ≠ 0 := by
        intro h0
        have hns := ((W a b).toAffine.nonsingular_iff' x₁ y₁).mp h₁
        simp only [W_a₁, W_a₂, W_a₃, W_a₄, zero_mul, add_zero, h0, mul_zero, zero_sub,
          neg_ne_zero, ne_eq, not_true_eq_false, or_false] at hns
        exact hns.2 (by rw [hd, h0, mul_zero])
      have hne : y₁ ≠ (W a b).toAffine.negY x₁ y₁ := by
        rw [negY_W]; intro h'
        exact hy0 ((mul_eq_zero.mp (show 2 * y₁ = 0 by linear_combination h')).resolve_left h2)
      refine ⟨fun h' => hne h'.2, ?_⟩
      rw [Affine.slope_of_Y_ne rfl hne]
      simp only [W_a₁, W_a₂, W_a₄, zero_mul, sub_zero, negY_W]
      rw [div_eq_iff (by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hy0)]
      linear_combination hd
    · refine ⟨fun h' => hx h'.1, ?_⟩
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      linear_combination hy₁ - hy₂
  rw [Point.add_some hc]
  refine Point.add_of_Y_eq ?_ ?_
  · simp only [Affine.addX, hs, W_a₁, W_a₂, zero_mul, add_zero]
    linear_combination -hl.e1
  · simp only [Affine.addY, Affine.negAddY, Affine.addX, hs, negY_W, W_a₁, W_a₂, zero_mul,
      add_zero]
    linear_combination l * hl.e1 - hy₁ + hy₃

end Line

/-- `homOfTriples` for maps between curves `W a b`, with the triple condition stated on lines:
a map of points that fixes `0`, commutes with negation and sends three points on a line to
three points with sum zero is additive. -/
def homOfLines [DecidableEq F] {a b a' b' : F} (h2 : (2 : F) ≠ 0)
    (ψ : (W a b).toAffine.Point → (W a' b').toAffine.Point) (h0 : ψ 0 = 0)
    (hneg : ∀ P, ψ (-P) = -ψ P)
    (hline : ∀ l n x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃, y₁ = l * x₁ + n → y₂ = l * x₂ + n →
      y₃ = l * x₃ + n → OnLine a b l n x₁ x₂ x₃ →
      ψ (Point.some x₁ y₁ h₁) + ψ (Point.some x₂ y₂ h₂) + ψ (Point.some x₃ y₃ h₃) = 0) :
    (W a b).toAffine.Point →+ (W a' b').toAffine.Point :=
  homOfTriples ψ h0 hneg fun P Q R hP hQ hR h => by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · exact absurd rfl hP
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · exact absurd rfl hQ
    rcases R with _ | ⟨x₃, y₃, h₃⟩
    · exact absurd rfl hR
    obtain ⟨l, n, hy₁, hy₂, hy₃, hl⟩ := onLine_of_add_add_eq_zero h2 h
    exact hline l n x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃ hy₁ hy₂ hy₃ hl

/-! ### Nonsingular curves -/

/-- `W a b` is an elliptic curve: `2 ≠ 0` and the discriminant `16 b² (a² - 4 b)` is nonzero. -/
def Ell (a b : F) : Prop := (2 : F) ≠ 0 ∧ b ^ 2 * (a ^ 2 - 4 * b) ≠ 0

theorem ell_iff_isElliptic (a b : F) : Ell a b ↔ (W a b).IsElliptic := by
  rw [W_isElliptic_iff, Ell]
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
    sub_eq_zero, not_or]

theorem Ell.nonsingular {a b x y : F} (hE : Ell a b) (h : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (W a b).toAffine.Nonsingular x y := by
  refine ((W a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp
    ((W_equation _ _ _ _).mpr h)
  have h16 : (16 : F) = 2 ^ 4 := by norm_num
  rw [W_Δ, mul_assoc, h16]
  exact mul_ne_zero (pow_ne_zero _ hE.1) hE.2

theorem eq_of_nonsingular {a b x y : F} (h : (W a b).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + a * x ^ 2 + b * x :=
  (W_equation _ _ _ _).mp h.1

theorem neg_some_eq [DecidableEq F] {a b x y : F} (h : (W a b).toAffine.Nonsingular x y)
    (h' : (W a b).toAffine.Nonsingular x (-y)) : -Point.some x y h = Point.some x (-y) h' := by
  rw [Point.neg_some]; exact some_congr rfl (negY_W a b x y)

/-! ### Translation `(x, y) ↦ (x - r, y)` -/

section Translate
variable [DecidableEq F] {a b a' b' r : F}

omit [DecidableEq F] in
theorem translate_ell (hE : Ell a b) (hr : r ^ 3 + a * r ^ 2 + b * r = 0)
    (ha : a' = a + 3 * r) (hb : b' = 3 * r ^ 2 + 2 * a * r + b) : Ell a' b' := by
  refine ⟨hE.1, ?_⟩
  have : b' ^ 2 * (a' ^ 2 - 4 * b') = b ^ 2 * (a ^ 2 - 4 * b) := by
    subst ha hb
    linear_combination (-(2 * a + 3 * r) * (-2 * a ^ 2 + 3 * a * r + 9 * b + 9 * r ^ 2)) * hr
  rw [this]; exact hE.2

/-- `(x, y) ↦ (x - r, y)`, from `y² = x³ + a x² + b x` to `y² = x³ + a' x² + b' x`, where
`r` is a root of `x³ + a x² + b x`. -/
def translateFun (hE' : Ell a' b') (hr : r ^ 3 + a * r ^ 2 + b * r = 0) (ha : a' = a + 3 * r)
    (hb : b' = 3 * r ^ 2 + 2 * a * r + b) : (W a b).toAffine.Point → (W a' b').toAffine.Point
  | .zero => 0
  | .some x y h => .some (x - r) y (hE'.nonsingular (by
      have := eq_of_nonsingular h; subst ha hb; linear_combination this + hr))

/-- Translation by a root `r` of `x³ + a x² + b x` is a group isomorphism; it sends `(r, 0)`
to `(0, 0)`. -/
def translate (hE : Ell a b) (hr : r ^ 3 + a * r ^ 2 + b * r = 0) (ha : a' = a + 3 * r)
    (hb : b' = 3 * r ^ 2 + 2 * a * r + b) : (W a b).toAffine.Point →+ (W a' b').toAffine.Point :=
  homOfLines hE.1 (translateFun (translate_ell hE hr ha hb) hr ha hb) rfl
    (by
      rintro (_ | ⟨x, y, h⟩)
      · rfl
      · simp only [Point.neg_some, translateFun]
        exact some_congr rfl (by rw [negY_W, negY_W]))
    (by
      intro l n x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃ hy₁ hy₂ hy₃ hl
      have hE' := translate_ell hE hr ha hb
      subst ha hb
      exact add_add_eq_zero_of_onLine hE'.1 (l := l) (n := n + l * r)
        (by rw [hy₁]; ring) (by rw [hy₂]; ring) (by rw [hy₃]; ring)
        ⟨by linear_combination hl.e1, by linear_combination hl.e2 - 2 * r * hl.e1,
          by linear_combination hl.e3 - r * hl.e2 + r ^ 2 * hl.e1 - hr⟩)

theorem translate_some (hE : Ell a b) (hr : r ^ 3 + a * r ^ 2 + b * r = 0)
    (ha : a' = a + 3 * r) (hb : b' = 3 * r ^ 2 + 2 * a * r + b) {x y : F}
    (h : (W a b).toAffine.Nonsingular x y) :
    ∃ h', translate hE hr ha hb (.some x y h) = .some (x - r) y h' := ⟨_, rfl⟩

end Translate

/-! ### Scaling `(x, y) ↦ (s² x, s³ y)` -/

section Scale
variable [DecidableEq F] {a b a' b' s : F}

omit [DecidableEq F] in
theorem scale_ell (hE : Ell a b) (hs : s ≠ 0) (ha : a' = s ^ 2 * a) (hb : b' = s ^ 4 * b) :
    Ell a' b' := by
  refine ⟨hE.1, ?_⟩
  have : b' ^ 2 * (a' ^ 2 - 4 * b') = s ^ 12 * (b ^ 2 * (a ^ 2 - 4 * b)) := by
    subst ha hb; ring
  rw [this]; exact mul_ne_zero (pow_ne_zero _ hs) hE.2

/-- `(x, y) ↦ (s² x, s³ y)`, from `y² = x³ + a x² + b x` to `y² = x³ + s² a x² + s⁴ b x`. -/
def scaleFun (hE' : Ell a' b') (ha : a' = s ^ 2 * a) (hb : b' = s ^ 4 * b) :
    (W a b).toAffine.Point → (W a' b').toAffine.Point
  | .zero => 0
  | .some x y h => .some (s ^ 2 * x) (s ^ 3 * y) (hE'.nonsingular (by
      have := eq_of_nonsingular h; subst ha hb; linear_combination s ^ 6 * this))

/-- Scaling is a group isomorphism (for `s ≠ 0`). -/
def scale (hE : Ell a b) (hs : s ≠ 0) (ha : a' = s ^ 2 * a) (hb : b' = s ^ 4 * b) :
    (W a b).toAffine.Point →+ (W a' b').toAffine.Point :=
  homOfLines hE.1 (scaleFun (scale_ell hE hs ha hb) ha hb) rfl
    (by
      rintro (_ | ⟨x, y, h⟩)
      · rfl
      · simp only [Point.neg_some, scaleFun]
        exact some_congr rfl (by rw [negY_W, negY_W]; ring))
    (by
      intro l n x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃ hy₁ hy₂ hy₃ hl
      have hE' := scale_ell hE hs ha hb
      subst ha hb
      exact add_add_eq_zero_of_onLine hE'.1 (l := s * l) (n := s ^ 3 * n)
        (by rw [hy₁]; ring) (by rw [hy₂]; ring) (by rw [hy₃]; ring)
        ⟨by linear_combination s ^ 2 * hl.e1, by linear_combination s ^ 4 * hl.e2,
          by linear_combination s ^ 6 * hl.e3⟩)

theorem scale_some (hE : Ell a b) (hs : s ≠ 0) (ha : a' = s ^ 2 * a) (hb : b' = s ^ 4 * b)
    {x y : F} (h : (W a b).toAffine.Nonsingular x y) :
    ∃ h', scale hE hs ha hb (.some x y h) = .some (s ^ 2 * x) (s ^ 3 * y) h' := ⟨_, rfl⟩

end Scale

/-! ### The 2-isogeny with kernel `{0, (0, 0)}` -/

section Velu
variable {a b a' b' : F}

theorem velu_ell (hE : Ell a b) (ha : a' = -2 * a) (hb : b' = a ^ 2 - 4 * b) : Ell a' b' := by
  refine ⟨hE.1, ?_⟩
  have : b' ^ 2 * (a' ^ 2 - 4 * b') = 16 * b * (a ^ 2 - 4 * b) ^ 2 := by subst ha hb; ring
  have hb0 : b ≠ 0 := fun h => hE.2 (by rw [h]; ring)
  have hd : a ^ 2 - 4 * b ≠ 0 := fun h => hE.2 (by rw [h]; ring)
  have h16 : (16 : F) = 2 ^ 4 := by norm_num
  rw [this, h16]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hE.1) hb0) (pow_ne_zero _ hd)

theorem velu_equation {x y : F} (hx : x ≠ 0) (h : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (y * (b - x ^ 2) / x ^ 2) ^ 2 = (y ^ 2 / x ^ 2) ^ 3 + -2 * a * (y ^ 2 / x ^ 2) ^ 2 +
      (a ^ 2 - 4 * b) * (y ^ 2 / x ^ 2) := by
  field_simp
  linear_combination (-y ^ 2 * (-a * x ^ 2 + b * x + x ^ 3 + y ^ 2)) * h

/-- The image line of `y = l x + n` (`n ≠ 0`): each point on it maps to the line
`Y = l' X + n'` with `l' = (b - l n)/n` and `n' = (a l n - b l² - n²)/n`. -/
theorem velu_line {l n x y : F} (hx : x ≠ 0) (hn : n ≠ 0) (hy : y = l * x + n)
    (h : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    y * (b - x ^ 2) / x ^ 2 = (b - l * n) / n * (y ^ 2 / x ^ 2) +
      (a * l * n - b * l ^ 2 - n ^ 2) / n := by
  subst hy
  field_simp
  linear_combination (l * n) * h

theorem velu_onLine {l n x₁ x₂ x₃ y₁ y₂ y₃ : F} (hn : n ≠ 0) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hx₃ : x₃ ≠ 0) (hy₁ : y₁ = l * x₁ + n) (hy₂ : y₂ = l * x₂ + n) (hy₃ : y₃ = l * x₃ + n)
    (hl : OnLine a b l n x₁ x₂ x₃) :
    OnLine (-2 * a) (a ^ 2 - 4 * b) ((b - l * n) / n) ((a * l * n - b * l ^ 2 - n ^ 2) / n)
      (y₁ ^ 2 / x₁ ^ 2) (y₂ ^ 2 / x₂ ^ 2) (y₃ ^ 2 / x₃ ^ 2) := by
  obtain ⟨e1, e2, e3⟩ := hl
  have ha : a = l ^ 2 - (x₁ + x₂ + x₃) := by linear_combination e1
  have hb : b = x₁ * x₂ + x₁ * x₃ + x₂ * x₃ + 2 * l * n := by linear_combination -e2
  subst ha hb hy₁ hy₂ hy₃
  -- After clearing denominators each goal is a polynomial identity modulo `x₁ x₂ x₃ = n²`;
  -- the coefficients are the quotients of the division by `n² - x₁ x₂ x₃`.
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-2*l*n*x₁^2*x₂^2*x₃ - 2*l*n*x₁^2*x₂*x₃^2 - 2*l*n*x₁*x₂^2*x₃^2 - n^2*x₁^2*x₂^2 - n^2*x₁^2*x₃^2 - n^2*x₂^2*x₃^2 - x₁^3*x₂^3*x₃ - 2*x₁^3*x₂^2*x₃^2 - x₁^3*x₂*x₃^3 - 2*x₁^2*x₂^3*x₃^2 - 2*x₁^2*x₂^2*x₃^3 - x₁*x₂^3*x₃^3) * e3
  · field_simp
    linear_combination (-4*l^3*n*x₁^2*x₂^2*x₃ - 4*l^3*n*x₁^2*x₂*x₃^2 - 4*l^3*n*x₁*x₂^2*x₃^2 - 2*l^2*n^2*x₁^2*x₂^2 - 4*l^2*n^2*x₁^2*x₂*x₃ - 2*l^2*n^2*x₁^2*x₃^2 - 4*l^2*n^2*x₁*x₂^2*x₃ - 4*l^2*n^2*x₁*x₂*x₃^2 - 2*l^2*n^2*x₂^2*x₃^2 - 2*l^2*x₁^3*x₂^3*x₃ - 4*l^2*x₁^3*x₂^2*x₃^2 - 2*l^2*x₁^3*x₂*x₃^3 - 4*l^2*x₁^2*x₂^3*x₃^2 - 4*l^2*x₁^2*x₂^2*x₃^3 - 2*l^2*x₁*x₂^3*x₃^3 - 2*l*n^3*x₁^2*x₂ - 2*l*n^3*x₁^2*x₃ - 2*l*n^3*x₁*x₂^2 - 2*l*n^3*x₁*x₃^2 - 2*l*n^3*x₂^2*x₃ - 2*l*n^3*x₂*x₃^2 - 2*l*n*x₁^3*x₂^2*x₃ - 2*l*n*x₁^3*x₂*x₃^2 - 2*l*n*x₁^2*x₂^3*x₃ - 6*l*n*x₁^2*x₂^2*x₃^2 - 2*l*n*x₁^2*x₂*x₃^3 - 2*l*n*x₁*x₂^3*x₃^2 - 2*l*n*x₁*x₂^2*x₃^3 - n^4*x₁^2 - n^4*x₂^2 - n^4*x₃^2 - n^2*x₁^3*x₂*x₃ - n^2*x₁*x₂^3*x₃ - n^2*x₁*x₂*x₃^3) * e3
  · field_simp
    linear_combination (-(l^2*x₁*x₂ + l^2*x₁*x₃ + l^2*x₂*x₃ + l*n*x₁ + l*n*x₂ + l*n*x₃ + n^2)*(2*l^3*n*x₁*x₂*x₃ + l^2*n^2*x₁*x₂ + l^2*n^2*x₁*x₃ + l^2*n^2*x₂*x₃ + l^2*x₁^2*x₂^2*x₃ + l^2*x₁^2*x₂*x₃^2 + l^2*x₁*x₂^2*x₃^2 + l*n^3*x₁ + l*n^3*x₂ + l*n^3*x₃ + l*n*x₁^2*x₂*x₃ + l*n*x₁*x₂^2*x₃ + l*n*x₁*x₂*x₃^2 + n^4 + n^2*x₁*x₂*x₃)) * e3

theorem velu_nonsingular (hE' : Ell a' b') (ha : a' = -2 * a) (hb : b' = a ^ 2 - 4 * b)
    {x y : F} (h : (W a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    (W a' b').toAffine.Nonsingular (y ^ 2 / x ^ 2) (y * (b - x ^ 2) / x ^ 2) :=
  hE'.nonsingular (by subst ha hb; exact velu_equation hx (eq_of_nonsingular h))

variable [DecidableEq F]

/-- The 2-isogeny with kernel `{0, (0, 0)}`:
`(x, y) ↦ (y²/x², y (b - x²)/x²)`, and `(0, 0) ↦ 0`. -/
def veluFun (hE' : Ell a' b') (ha : a' = -2 * a) (hb : b' = a ^ 2 - 4 * b) :
    (W a b).toAffine.Point → (W a' b').toAffine.Point
  | .zero => 0
  | .some x y h => if hx : x = 0 then 0 else
      .some (y ^ 2 / x ^ 2) (y * (b - x ^ 2) / x ^ 2) (velu_nonsingular hE' ha hb h hx)

theorem veluFun_some (hE' : Ell a' b') (ha : a' = -2 * a) (hb : b' = a ^ 2 - 4 * b) {x y : F}
    (h : (W a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    veluFun hE' ha hb (.some x y h) = .some _ _ (velu_nonsingular hE' ha hb h hx) := by
  simp [veluFun, hx]

theorem veluFun_some_zero (hE' : Ell a' b') (ha : a' = -2 * a) (hb : b' = a ^ 2 - 4 * b)
    {x y : F} (h : (W a b).toAffine.Nonsingular x y) (hx : x = 0) :
    veluFun hE' ha hb (.some x y h) = 0 := by
  simp [veluFun, hx]

/-- Two points on a line through `(0, 0)` have opposite images. -/
theorem veluFun_pair (hE : Ell a b) (hE' : Ell a' b') (ha : a' = -2 * a)
    (hb : b' = a ^ 2 - 4 * b) {l x₁ x₂ x₃ y₁ y₂ : F} {h₁ : (W a b).toAffine.Nonsingular x₁ y₁}
    {h₂ : (W a b).toAffine.Nonsingular x₂ y₂} (hy₁ : y₁ = l * x₁ + 0) (hy₂ : y₂ = l * x₂ + 0)
    (hl : OnLine a b l 0 x₁ x₂ x₃) (hx₃ : x₃ = 0) :
    veluFun hE' ha hb (.some x₁ y₁ h₁) + veluFun hE' ha hb (.some x₂ y₂ h₂) = 0 := by
  have hb0 : b ≠ 0 := fun h => hE.2 (by rw [h]; ring)
  have h12 : x₁ * x₂ = b := by have := hl.e2; rw [hx₃] at this; linear_combination this
  have hx₁ : x₁ ≠ 0 := fun h => hb0 (by rw [← h12, h, zero_mul])
  have hx₂ : x₂ ≠ 0 := fun h => hb0 (by rw [← h12, h, mul_zero])
  rw [veluFun_some _ _ _ _ hx₁, veluFun_some _ _ _ _ hx₂]
  refine Point.add_of_Y_eq ?_ ?_
  · rw [hy₁, hy₂]; field_simp; ring
  · rw [negY_W, hy₁, hy₂, ← h12]; field_simp; ring

/-- **The 2-isogeny with kernel `{0, (0, 0)}` is a group homomorphism.** -/
def velu (hE : Ell a b) (ha : a' = -2 * a) (hb : b' = a ^ 2 - 4 * b) :
    (W a b).toAffine.Point →+ (W a' b').toAffine.Point :=
  homOfLines hE.1 (veluFun (velu_ell hE ha hb) ha hb) rfl
    (by
      rintro (_ | ⟨x, y, h⟩)
      · rfl
      · simp only [Point.neg_some, veluFun]
        split_ifs with hx
        · rw [neg_zero]
        · rw [Point.neg_some]
          exact some_congr (by rw [negY_W]; ring) (by rw [negY_W, negY_W]; ring))
    (by
      intro l n x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃ hy₁ hy₂ hy₃ hl
      have hE' := velu_ell hE ha hb
      by_cases hn : n = 0
      · subst hn
        have h0 : x₁ * x₂ * x₃ = 0 := by rw [hl.e3]; ring
        rcases mul_eq_zero.mp h0 with h0 | hx₃
        · rcases mul_eq_zero.mp h0 with hx₁ | hx₂
          · rw [veluFun_some_zero _ _ _ _ hx₁, zero_add]
            exact veluFun_pair hE hE' ha hb hy₂ hy₃
              ⟨by linear_combination hl.e1, by linear_combination hl.e2,
                by linear_combination hl.e3⟩ hx₁
          · rw [veluFun_some_zero _ _ _ _ hx₂, add_zero]
            exact veluFun_pair hE hE' ha hb hy₁ hy₃
              ⟨by linear_combination hl.e1, by linear_combination hl.e2,
                by linear_combination hl.e3⟩ hx₂
        · rw [veluFun_some_zero _ _ _ _ hx₃, add_zero]
          exact veluFun_pair hE hE' ha hb hy₁ hy₂ hl hx₃
      · have h0 : x₁ * x₂ * x₃ ≠ 0 := by rw [hl.e3]; exact pow_ne_zero _ hn
        have hx₁ : x₁ ≠ 0 := fun h => h0 (by rw [h]; ring)
        have hx₂ : x₂ ≠ 0 := fun h => h0 (by rw [h]; ring)
        have hx₃ : x₃ ≠ 0 := fun h => h0 (by rw [h]; ring)
        rw [veluFun_some _ _ _ _ hx₁, veluFun_some _ _ _ _ hx₂, veluFun_some _ _ _ _ hx₃]
        have hl' := velu_onLine hn hx₁ hx₂ hx₃ hy₁ hy₂ hy₃ hl
        rw [← ha, ← hb] at hl'
        exact add_add_eq_zero_of_onLine hE'.1
          (velu_line hx₁ hn hy₁ (eq_of_nonsingular h₁))
          (velu_line hx₂ hn hy₂ (eq_of_nonsingular h₂))
          (velu_line hx₃ hn hy₃ (eq_of_nonsingular h₃)) hl')

theorem velu_some (hE : Ell a b) (ha : a' = -2 * a) (hb : b' = a ^ 2 - 4 * b) {x y : F}
    (h : (W a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ h', velu hE ha hb (.some x y h) = .some (y ^ 2 / x ^ 2) (y * (b - x ^ 2) / x ^ 2) h' :=
  ⟨_, veluFun_some (velu_ell hE ha hb) ha hb h hx⟩

theorem velu_some_zero (hE : Ell a b) (ha : a' = -2 * a) (hb : b' = a ^ 2 - 4 * b) {x y : F}
    (h : (W a b).toAffine.Nonsingular x y) (hx : x = 0) : velu hE ha hb (.some x y h) = 0 :=
  veluFun_some_zero (velu_ell hE ha hb) ha hb h hx

end Velu

end Isogeny2
end MikeVerification.Math
