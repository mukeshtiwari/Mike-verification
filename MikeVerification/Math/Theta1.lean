import MikeVerification.Math.Isogeny2
import MikeVerification.Math.IsogenyChain
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# Level-2 theta coordinates on an elliptic curve

The theta formulas of `Impl.Theta` (doubling, 2-isogenies) are the dimension-4 instances of
formulas that make sense in every dimension `g`, on vectors indexed by `(ℤ/2)^g`. This file
gives the formulas their geometric meaning in dimension 1, on Mathlib's elliptic curves.
`Math.ThetaProduct` extends this to products of elliptic curves.

A level-2 theta null point `(a : b)` (with `a b (a² + b²)(a² - b²) ≠ 0`) determines the
Montgomery curve `E_A`, `A = montA a b = -(α + 1/α)`, `α = (a² + b²)/(2ab)`. A theta point
`(x : z)` corresponds to the Montgomery abscissa `(X : Z) = (a x - b z : b x - a z)`
(`ThetaRep`). The neutral point is `(a : b)`, and the points of order 2 are `(b : a) ↦ (0, 0)`
and `(a : -b) ↦ (α, 0)`, `(b : -a) ↦ (1/α, 0)`.

With `H (x, z) = (x + z, x - z)`, `⊙` the coordinatewise product and `⁻¹` the coordinatewise
inverse:

* `double_rep` (**doubling**): `double (a, b) θ = H(H(θ⊙²)⊙² ⊙ H((a, b)⊙²)⁻¹) ⊙ (a, b)⁻¹`
  represents `[2]P` whenever `θ` represents `P`;
* `iso_rep` (**the 2-isogeny**): if `r² = a² + b²` and `s² = a² - b²`, then
  `eval (r, s)⁻¹ θ = H(H(θ⊙²) ⊙ (r, s)⁻¹)` represents `ψ P` on the curve with theta null
  point `H(r, s) = (r + s, r - s)`, where `ψ = iso hd` is a group homomorphism
  (`Math.Isogeny2`: translation of `(α, 0)` to `(0, 0)`, the 2-isogeny with kernel
  `{0, (0, 0)}`, rescaling by `s₀`, `s₀² = α`) with kernel `{0, (α, 0)}` (`iso_eq_zero_iff`).
-/

namespace MikeVerification.Math
namespace Theta1
open Isogeny2

variable {F : Type*} [Field F]

/-! ### Dimension-1 theta arithmetic -/

/-- The Hadamard transform in dimension 1. -/
def had (θ : F × F) : F × F := (θ.1 + θ.2, θ.1 - θ.2)
/-- Coordinatewise square. -/
def sq (θ : F × F) : F × F := (θ.1 ^ 2, θ.2 ^ 2)
/-- Coordinatewise product. -/
def mul (θ η : F × F) : F × F := (θ.1 * η.1, θ.2 * η.2)
/-- Coordinatewise inverse. -/
def inv (θ : F × F) : F × F := (θ.1⁻¹, θ.2⁻¹)

/-- Doubling with theta null point `O`: `H(H(θ⊙²)⊙² ⊙ H(O⊙²)⁻¹) ⊙ O⁻¹`. -/
def double (O θ : F × F) : F × F := mul (had (mul (sq (had (sq θ))) (inv (had (sq O))))) (inv O)

/-- Image under the 2-isogeny whose codomain has inverse dual null point `I`:
`H(H(θ⊙²) ⊙ I)`. -/
def eval (I θ : F × F) : F × F := had (mul (had (sq θ)) I)

/-! ### The curve of a theta null point -/

/-- `α = (a² + b²)/(2ab)`, the abscissa of the point of order 2 with theta coordinates
`(a : -b)`. -/
def α (a b : F) : F := (a ^ 2 + b ^ 2) / (2 * a * b)

/-- The Montgomery coefficient of the curve with theta null point `(a : b)`. -/
def montA (a b : F) : F := -((a ^ 2 + b ^ 2) ^ 2 + 4 * a ^ 2 * b ^ 2) / (2 * a * b * (a ^ 2 + b ^ 2))

/-- A nondegenerate theta null point. -/
structure Null (a b : F) : Prop where
  two : (2 : F) ≠ 0
  a0 : a ≠ 0
  b0 : b ≠ 0
  plus : a ^ 2 + b ^ 2 ≠ 0
  minus : a ^ 2 - b ^ 2 ≠ 0

variable {a b : F}

theorem montA_eq (hn : Null a b) : montA a b = -(α a b + 1 / α a b) := by
  have := hn.two; have := hn.a0; have := hn.b0; have := hn.plus
  rw [montA, α]; field_simp; ring

theorem Null.ell (hn : Null a b) : Ell (montA a b) 1 := by
  refine ⟨hn.two, ?_⟩
  have := hn.two; have := hn.a0; have := hn.b0; have := hn.plus
  have h : (1 : F) ^ 2 * (montA a b ^ 2 - 4 * 1) =
      (a ^ 2 - b ^ 2) ^ 4 / (2 * a * b * (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [montA]; field_simp; ring
  rw [h]
  exact div_ne_zero (pow_ne_zero _ hn.minus)
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hn.two hn.a0) hn.b0) hn.plus))

/-! ### Representation of points by theta coordinates -/

/-- The Montgomery projective abscissa `(X : Z)` of the theta point `θ`. -/
def toMont (a b : F) (θ : F × F) : F × F := (a * θ.1 - b * θ.2, b * θ.1 - a * θ.2)

/-- `θ` is a theta point (with null point `(a : b)`) of the point `P` of `E_A`, `A = montA a b`:
the neutral point has theta coordinates proportional to `(a : b)`, and `(u, y)` has
`(a x - b z : b x - a z) = (u : 1)`. -/
def ThetaRep (a b : F) (P : (Mont (montA a b)).toAffine.Point) (θ : F × F) : Prop :=
  match P with
  | .zero => θ ≠ 0 ∧ (toMont a b θ).2 = 0
  | .some u _ _ => (toMont a b θ).2 ≠ 0 ∧ (toMont a b θ).1 = u * (toMont a b θ).2

/-- A nonzero theta point with `b x = a z` represents `0`. -/
theorem thetaRep_zero {θ : F × F} (h0 : θ ≠ 0) (h : (toMont a b θ).2 = 0) :
    ThetaRep a b 0 θ := ⟨h0, h⟩

/-- `toMont` is injective for a nondegenerate null point. -/
theorem toMont_ne_zero (hn : Null a b) {θ : F × F} (h : θ ≠ 0) : toMont a b θ ≠ 0 := by
  intro h'
  simp only [toMont, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h'
  obtain ⟨h1, h2⟩ := h'
  apply h
  have e1 : (a ^ 2 - b ^ 2) * θ.1 = 0 := by linear_combination a * h1 - b * h2
  have e2 : (a ^ 2 - b ^ 2) * θ.2 = 0 := by linear_combination b * h1 - a * h2
  exact Prod.ext ((mul_eq_zero.mp e1).resolve_left hn.minus)
    ((mul_eq_zero.mp e2).resolve_left hn.minus)

/-! ### Doubling -/

/-- The theta doubling formula is Montgomery's `xDBL`, up to the constant `2/(a² - b²)³`. -/
theorem toMont_double (hn : Null a b) (θ : F × F) :
    toMont a b (double (a, b) θ) =
      (2 / (a ^ 2 - b ^ 2) ^ 3 * ((toMont a b θ).1 ^ 2 - (toMont a b θ).2 ^ 2) ^ 2,
       2 / (a ^ 2 - b ^ 2) ^ 3 * (4 * (toMont a b θ).1 * (toMont a b θ).2 *
        ((toMont a b θ).1 ^ 2 + montA a b * (toMont a b θ).1 * (toMont a b θ).2 +
          (toMont a b θ).2 ^ 2))) := by
  have := hn.two; have := hn.a0; have := hn.b0; have := hn.plus; have := hn.minus
  have hm : a ^ 2 + -b ^ 2 ≠ 0 := by rw [← sub_eq_add_neg]; exact hn.minus
  obtain ⟨x, z⟩ := θ
  simp only [double, toMont, had, sq, mul, inv, montA, Prod.mk.injEq]
  constructor <;> (field_simp; ring)

variable [DecidableEq F]

/-- **Theta doubling computes `[2]P`.** -/
theorem double_rep (hn : Null a b) {P : (Mont (montA a b)).toAffine.Point} {θ : F × F}
    (h : ThetaRep a b P θ) : ThetaRep a b ((2 : ℕ) • P) (double (a, b) θ) := by
  have hκ : (2 : F) / (a ^ 2 - b ^ 2) ^ 3 ≠ 0 := div_ne_zero hn.two (pow_ne_zero _ hn.minus)
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero hn.two hn.two
  have hD := toMont_double hn θ
  -- `double θ ≠ 0` as soon as its Montgomery abscissa is not `(0 : 0)`
  have hne : (toMont a b (double (a, b) θ)).1 ≠ 0 → double (a, b) θ ≠ 0 := by
    intro hX h0; rw [h0] at hX; simp [toMont] at hX
  obtain ⟨X, hX⟩ : ∃ X, (toMont a b θ).1 = X := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z, (toMont a b θ).2 = Z := ⟨_, rfl⟩
  rw [hX, hZd] at hD
  rcases P with _ | ⟨u, y, hP⟩
  · obtain ⟨h0, hZ⟩ := h
    rw [hZd] at hZ; subst hZ
    have hX0 : X ≠ 0 := by
      intro hX0; exact toMont_ne_zero hn h0 (Prod.ext (by rw [hX, hX0]; rfl) hZd)
    change ThetaRep a b ((2 : ℕ) • (0 : (Mont (montA a b)).toAffine.Point)) _
    rw [nsmul_zero]
    have h1 : (toMont a b (double (a, b) θ)).1 ≠ 0 := by
      rw [hD]
      exact mul_ne_zero hκ (by
        rw [show (X ^ 2 - 0 ^ 2) ^ 2 = X ^ 4 by ring]; exact pow_ne_zero _ hX0)
    exact ⟨hne h1, by rw [hD]; ring⟩
  · obtain ⟨hZ, hXu⟩ := h
    rw [hX, hZd] at hXu; rw [hZd] at hZ; subst hXu
    have hA := hn.ell
    have eq := (W_equation _ _ _ _).mp hP.1
    by_cases hy : y = 0
    · -- `P` has order 2, so `[2]P = 0`
      subst hy
      have h2P : (2 : ℕ) • Point.some u 0 hP = 0 := by
        rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by simp [Affine.negY])
      have hc : u * (u ^ 2 + montA a b * u + 1) = 0 := by linear_combination -eq
      have hu : (u ^ 2 - 1) ^ 2 ≠ 0 := by
        refine pow_ne_zero _ fun h1 => ?_
        rcases mul_eq_zero.mp hc with hu | hu
        · rw [hu] at h1; norm_num at h1
        · apply hA.2
          have : montA a b * u = -2 := by linear_combination hu - h1
          have hu2 : u ^ 2 = 1 := by linear_combination h1
          linear_combination (montA a b * u - 2) * this - montA a b ^ 2 * hu2
      rw [h2P]
      have h1 : (toMont a b (double (a, b) θ)).1 ≠ 0 := by
        rw [hD]
        refine mul_ne_zero hκ ?_
        rw [show ((u * Z) ^ 2 - Z ^ 2) ^ 2 = Z ^ 4 * (u ^ 2 - 1) ^ 2 by ring]
        exact mul_ne_zero (pow_ne_zero _ hZ) hu
      refine ⟨hne h1, ?_⟩
      rw [hD]
      linear_combination (2 / (a ^ 2 - b ^ 2) ^ 3 * 4 * Z ^ 4) * hc
    · obtain ⟨y', hP', e⟩ := Isogeny4.two_nsmul_some hn.two hP hy
      rw [e]
      have hc : u * (u ^ 2 + montA a b * u + 1) ≠ 0 := by
        rw [show u * (u ^ 2 + montA a b * u + 1) = y ^ 2 by linear_combination -eq]
        exact pow_ne_zero _ hy
      have hZ' : (toMont a b (double (a, b) θ)).2 ≠ 0 := by
        rw [hD]
        refine mul_ne_zero hκ ?_
        rw [show 4 * (u * Z) * Z * ((u * Z) ^ 2 + montA a b * (u * Z) * Z + Z ^ 2) =
          4 * Z ^ 4 * (u * (u ^ 2 + montA a b * u + 1)) by ring]
        exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero _ hZ)) hc
      refine ⟨hZ', ?_⟩
      rw [hD, Isogeny4.dbl]
      dsimp only
      generalize (2 : F) / (a ^ 2 - b ^ 2) ^ 3 = κ
      generalize hD' : u * (u ^ 2 + montA a b * u + 1) = D at hc
      rw [show 4 * (u * Z) * Z * ((u * Z) ^ 2 + montA a b * (u * Z) * Z + Z ^ 2) =
        4 * D * Z ^ 4 by rw [← hD']; ring]
      field_simp

/-! ### The 2-isogeny -/

/-- The data of the theta 2-isogeny from the curve with theta null point `(a : b)`: the dual
null point `(r : s)` of the codomain, `r² = a² + b²`, `s² = a² - b²` (so that the codomain has
theta null point `H(r, s) = (r + s : r - s)`), and a square root `s₀` of `α`. -/
structure IsoData (a b r s s₀ : F) : Prop where
  null : Null a b
  r2 : r ^ 2 = a ^ 2 + b ^ 2
  s2 : s ^ 2 = a ^ 2 - b ^ 2
  s₀2 : s₀ ^ 2 = α a b

variable {r s s₀ : F}

omit [DecidableEq F] in
theorem IsoData.r0 (hd : IsoData a b r s s₀) : r ≠ 0 := by
  rintro rfl; exact hd.null.plus (by rw [← hd.r2]; ring)

omit [DecidableEq F] in
theorem IsoData.s0 (hd : IsoData a b r s s₀) : s ≠ 0 := by
  rintro rfl; exact hd.null.minus (by rw [← hd.s2]; ring)

omit [DecidableEq F] in
/-- The eval formula is the scaled Vélu map, up to the constant `8ab/(r s³)`. -/
theorem toMont_eval (hd : IsoData a b r s s₀) (θ : F × F) :
    toMont (r + s) (r - s) (eval (inv (r, s)) θ) =
      (8 * a * b / (r * s ^ 3) * ((toMont a b θ).1 * (α a b * (toMont a b θ).1 -
        (toMont a b θ).2)),
       8 * a * b / (r * s ^ 3) * ((toMont a b θ).2 * ((toMont a b θ).1 -
        α a b * (toMont a b θ).2))) := by
  have hn := hd.null
  have := hn.two; have := hn.a0; have := hn.b0; have := hd.r0; have := hd.s0
  obtain ⟨x, z⟩ := θ
  simp only [eval, toMont, had, sq, mul, inv, α, Prod.mk.injEq]
  constructor
  · field_simp
    linear_combination (4 * s ^ 2 * (x - z) * (x + z)) * hd.r2 +
      (4 * (2 * a ^ 2 * x ^ 2 - 2 * b ^ 2 * z ^ 2 + s ^ 2 * x ^ 2 + s ^ 2 * z ^ 2)) * hd.s2
  · field_simp
    linear_combination (4 * s ^ 2 * (x - z) * (x + z)) * hd.r2 +
      (-4 * (2 * a ^ 2 * z ^ 2 - 2 * b ^ 2 * x ^ 2 + s ^ 2 * x ^ 2 + s ^ 2 * z ^ 2)) * hd.s2

omit [DecidableEq F] in
/-- The codomain theta null point `(r + s : r - s)` is nondegenerate. -/
theorem IsoData.cod (hd : IsoData a b r s s₀) : Null (r + s) (r - s) := by
  have hn := hd.null
  have h2 : (r + s) * (r - s) = 2 * b ^ 2 := by linear_combination hd.r2 - hd.s2
  refine ⟨hn.two, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have : (r + s) * (r - s) = 0 := by rw [h, zero_mul]
    exact mul_ne_zero hn.two (pow_ne_zero 2 hn.b0) (by rw [← h2, this])
  · have : (r + s) * (r - s) = 0 := by rw [h, mul_zero]
    exact mul_ne_zero hn.two (pow_ne_zero 2 hn.b0) (by rw [← h2, this])
  · have : (r + s) ^ 2 + (r - s) ^ 2 = 2 * 2 * a ^ 2 := by
      linear_combination 2 * hd.r2 + 2 * hd.s2
    rw [this]; exact mul_ne_zero (mul_ne_zero hn.two hn.two) (pow_ne_zero 2 hn.a0)
  · have : (r + s) ^ 2 - (r - s) ^ 2 = 2 * 2 * (r * s) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero hn.two hn.two) (mul_ne_zero hd.r0 hd.s0)

/-- Coefficients of the curve after translating `(α, 0)` to `(0, 0)`. -/
def a₁ (a b : F) : F := montA a b + 3 * α a b
def b₁ (a b : F) : F := 3 * α a b ^ 2 + 2 * montA a b * α a b + 1

omit [DecidableEq F] in
theorem root (hn : Null a b) : α a b ^ 3 + montA a b * α a b ^ 2 + 1 * α a b = 0 := by
  have := hn.two; have := hn.a0; have := hn.b0; have := hn.plus
  rw [montA, α]; field_simp; ring

omit [DecidableEq F] in
theorem montA_cod (hd : IsoData a b r s s₀) :
    montA (r + s) (r - s) = s₀ ^ 2 * (-2 * a₁ a b) := by
  have hn := hd.null
  have := hn.two; have := hn.a0; have := hn.b0; have := hn.plus
  have : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero hn.two hn.two
  have h1 : (r + s) ^ 2 + (r - s) ^ 2 = 4 * a ^ 2 := by linear_combination 2 * hd.r2 + 2 * hd.s2
  have h2 : (r + s) * (r - s) = 2 * b ^ 2 := by linear_combination hd.r2 - hd.s2
  rw [montA, show ((r + s) ^ 2 + (r - s) ^ 2) ^ 2 + 4 * (r + s) ^ 2 * (r - s) ^ 2 =
      ((r + s) ^ 2 + (r - s) ^ 2) ^ 2 + 4 * ((r + s) * (r - s)) ^ 2 by ring,
    show 2 * (r + s) * (r - s) * ((r + s) ^ 2 + (r - s) ^ 2) =
      2 * ((r + s) * (r - s)) * ((r + s) ^ 2 + (r - s) ^ 2) by ring, h1, h2, hd.s₀2, a₁, montA, α]
  field_simp
  ring

omit [DecidableEq F] in
theorem one_cod (hd : IsoData a b r s s₀) :
    (1 : F) = s₀ ^ 4 * (a₁ a b ^ 2 - 4 * b₁ a b) := by
  have hn := hd.null
  have := hn.two; have := hn.a0; have := hn.b0; have := hn.plus; have := hn.minus
  rw [show s₀ ^ 4 = (s₀ ^ 2) ^ 2 by ring, hd.s₀2, a₁, b₁, montA, α]
  field_simp
  ring

/-- **The theta 2-isogeny**, as a group homomorphism `E_A → E_{A'}` between the curves with
theta null points `(a : b)` and `(r + s : r - s)`: translation of `(α, 0)` to `(0, 0)`, the
2-isogeny with kernel `{0, (0, 0)}`, and rescaling by `s₀`. -/
def iso (hd : IsoData a b r s s₀) :
    (Mont (montA a b)).toAffine.Point →+ (Mont (montA (r + s) (r - s))).toAffine.Point :=
  have hE₁ : Ell (a₁ a b) (b₁ a b) := translate_ell hd.null.ell (root hd.null) rfl rfl
  have hE₂ : Ell (-2 * a₁ a b) (a₁ a b ^ 2 - 4 * b₁ a b) := velu_ell hE₁ rfl rfl
  have hs₀ : s₀ ≠ 0 := by
    rintro rfl
    have h := one_cod hd
    norm_num at h
  (scale hE₂ hs₀ (montA_cod hd) (one_cod hd)).comp <|
    (velu hE₁ rfl rfl).comp (translate hd.null.ell (root hd.null) rfl rfl)

omit [DecidableEq F] in
theorem α_ne_zero (hn : Null a b) : α a b ≠ 0 :=
  div_ne_zero hn.plus (mul_ne_zero (mul_ne_zero hn.two hn.a0) hn.b0)

omit [DecidableEq F] in
theorem α_sq_ne_one (hn : Null a b) : α a b ^ 2 - 1 ≠ 0 := by
  have := hn.two; have := hn.a0; have := hn.b0
  have h : α a b ^ 2 - 1 = (a ^ 2 - b ^ 2) ^ 2 / (2 * a * b) ^ 2 := by
    rw [α]; field_simp; ring
  rw [h]; exact div_ne_zero (pow_ne_zero _ hn.minus)
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hn.two hn.a0) hn.b0))

/-- Off the kernel, `iso` is `(u, y) ↦ (s₀² y²/(u - α)², …)`. -/
theorem iso_some (hd : IsoData a b r s s₀) {u y : F}
    (h : (Mont (montA a b)).toAffine.Nonsingular u y) (hu : u - α a b ≠ 0) :
    ∃ Y h', iso hd (.some u y h) = .some (s₀ ^ 2 * (y ^ 2 / (u - α a b) ^ 2)) Y h' := by
  simp only [iso, AddMonoidHom.coe_comp, Function.comp_apply]
  obtain ⟨h₁, e₁⟩ := translate_some (a' := a₁ a b) (b' := b₁ a b) hd.null.ell (root hd.null) rfl rfl h
  rw [e₁]
  obtain ⟨h₂, e₂⟩ := velu_some (a' := -2 * a₁ a b) (b' := a₁ a b ^ 2 - 4 * b₁ a b)
    (translate_ell (a' := a₁ a b) (b' := b₁ a b) hd.null.ell (root hd.null) rfl rfl) rfl rfl h₁ hu
  rw [e₂]
  obtain ⟨h₃, e₃⟩ := scale_some (velu_ell (a' := -2 * a₁ a b) (b' := a₁ a b ^ 2 - 4 * b₁ a b)
    (translate_ell (a' := a₁ a b) (b' := b₁ a b) hd.null.ell (root hd.null) rfl rfl)
    rfl rfl) _ (montA_cod hd) (one_cod hd) h₂
  rw [e₃]
  exact ⟨_, h₃, rfl⟩

/-- The point `(α, 0)` is in the kernel of `iso`. -/
theorem iso_some_α (hd : IsoData a b r s s₀) {u y : F}
    (h : (Mont (montA a b)).toAffine.Nonsingular u y) (hu : u - α a b = 0) :
    iso hd (.some u y h) = 0 := by
  simp only [iso, AddMonoidHom.coe_comp, Function.comp_apply]
  obtain ⟨h₁, e₁⟩ := translate_some (a' := a₁ a b) (b' := b₁ a b) hd.null.ell (root hd.null) rfl rfl h
  rw [e₁, velu_some_zero (a' := -2 * a₁ a b) (b' := a₁ a b ^ 2 - 4 * b₁ a b) _ rfl rfl h₁ hu,
    map_zero]

/-- **The kernel of the theta 2-isogeny is `{0, (α, 0)}`**, the point with theta coordinates
`(a : -b)`. -/
theorem iso_eq_zero_iff (hd : IsoData a b r s s₀) {u y : F}
    (h : (Mont (montA a b)).toAffine.Nonsingular u y) : iso hd (.some u y h) = 0 ↔ u = α a b := by
  constructor
  · intro h0
    by_contra hu
    obtain ⟨Y, h', e⟩ := iso_some hd h (sub_ne_zero.mpr hu)
    rw [e] at h0
    exact Point.some_ne_zero h' h0
  · intro hu; exact iso_some_α hd h (sub_eq_zero.mpr hu)

/-- **The theta 2-isogeny formula computes `iso`.** If `θ` represents `P` on the curve with theta
null point `(a : b)`, then `H(H(θ⊙²) ⊙ (r, s)⁻¹)` represents `iso hd P` on the curve with theta
null point `(r + s : r - s)`. -/
theorem iso_rep (hd : IsoData a b r s s₀) {P : (Mont (montA a b)).toAffine.Point} {θ : F × F}
    (h : ThetaRep a b P θ) : ThetaRep (r + s) (r - s) (iso hd P) (eval (inv (r, s)) θ) := by
  have hn := hd.null
  have hκ : 8 * a * b / (r * s ^ 3) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ hn.a0) hn.b0)
      (mul_ne_zero hd.r0 (pow_ne_zero _ hd.s0))
    rw [show (8 : F) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ hn.two
  have hE := toMont_eval hd θ
  have hne : (toMont (r + s) (r - s) (eval (inv (r, s)) θ)).1 ≠ 0 →
      eval (inv (r, s)) θ ≠ 0 := by
    intro hX h0; rw [h0] at hX; simp [toMont] at hX
  have hα := α_ne_zero hn
  obtain ⟨X, hX⟩ : ∃ X, (toMont a b θ).1 = X := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z, (toMont a b θ).2 = Z := ⟨_, rfl⟩
  rw [hX, hZd] at hE
  rcases P with _ | ⟨u, y, hP⟩
  · obtain ⟨h0, hZ⟩ := h
    rw [hZd] at hZ; subst hZ
    have hX0 : X ≠ 0 := by
      intro hX0; exact toMont_ne_zero hn h0 (Prod.ext (by rw [hX, hX0]; rfl) hZd)
    change ThetaRep _ _ (iso hd 0) _
    rw [map_zero]
    have h1 : (toMont (r + s) (r - s) (eval (inv (r, s)) θ)).1 ≠ 0 := by
      rw [hE]
      exact mul_ne_zero hκ (by
        rw [show X * (α a b * X - 0) = α a b * X ^ 2 by ring]
        exact mul_ne_zero hα (pow_ne_zero _ hX0))
    exact ⟨hne h1, by rw [hE]; ring⟩
  · obtain ⟨hZ, hXu⟩ := h
    rw [hX, hZd] at hXu; rw [hZd] at hZ; subst hXu
    have eq := (W_equation _ _ _ _).mp hP.1
    by_cases hu : u - α a b = 0
    · rw [iso_some_α hd hP hu]
      have hu' : u = α a b := sub_eq_zero.mp hu
      have h1 : (toMont (r + s) (r - s) (eval (inv (r, s)) θ)).1 ≠ 0 := by
        rw [hE, hu']
        refine mul_ne_zero hκ ?_
        rw [show α a b * Z * (α a b * (α a b * Z) - Z) = α a b * Z ^ 2 * (α a b ^ 2 - 1) by ring]
        exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero _ hZ)) (α_sq_ne_one hn)
      exact ⟨hne h1, by rw [hE, hu']; ring⟩
    · obtain ⟨Y, h', e⟩ := iso_some hd hP hu
      rw [e]
      have h2 : (toMont (r + s) (r - s) (eval (inv (r, s)) θ)).2 ≠ 0 := by
        rw [hE]
        refine mul_ne_zero hκ ?_
        rw [show Z * (u * Z - α a b * Z) = Z ^ 2 * (u - α a b) by ring]
        exact mul_ne_zero (pow_ne_zero _ hZ) hu
      refine ⟨h2, ?_⟩
      rw [hE, hd.s₀2]
      dsimp only
      rw [eq]
      have hA := montA_eq hn
      generalize 8 * a * b / (r * s ^ 3) = κ
      rw [hA]
      field_simp
      ring

end Theta1
end MikeVerification.Math
