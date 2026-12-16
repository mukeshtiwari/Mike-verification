import MikeVerification.Math.Isogeny2
import MikeVerification.Math.Isogeny4
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# The 4-isogeny is a group homomorphism with kernel `⟨K⟩`

`Math.Isogeny4` proves that the `x`-only formulas of Costello–Hisil send points of `E_A` to
points of `E_{A'}`, `A' = 4t⁴ - 2`, and that exactly the abscissae of `⟨K⟩` go to infinity. It
does not show that the map of points is a homomorphism. Here the 4-isogeny is built as a
composite of maps from `Math.Isogeny2`, each of them additive:

`E_A --τ_α--> · --ψ₂--> · --τ_β--> · --ψ₂--> · --σ_s--> E_{A'}`

where `τ_α` moves `[2]K = (α, 0)`, `α = (t² + 1)/(2t)`, to `(0, 0)`, `ψ₂` is the 2-isogeny with
kernel `{0, (0, 0)}`, `τ_β` moves the image `(β, 0)`, `β = 2t³/(t² + 1)`, of `K` to `(0, 0)`, and
`σ_s` rescales by `s` with `2 s² = -t (t² + 1)` to land on the Montgomery form.

* `iso4 : (Mont A).Point →+ (Mont (coeff t)).Point` is a group homomorphism by construction;
* `iso4_some`: off the kernel its `x`-coordinate is `φ(x) = num t x / den t x`, the function the
  projective formulas compute (`Isogeny4.eval_eq_phi`);
* `iso4_eq_zero_iff`: a point `(x, y)` maps to `0` exactly when `den t x = 0`, i.e. `x = t` or
  `x = α`; with `mem_zmultiples_iff` this is the kernel `⟨K⟩ = {0, ±K, [2]K}` for any `K = (t, y₄)`.

The intermediate curves are written with coefficients in `t` only; `A` enters only through
`Rel A t : 2 t (t² + 1) A = -(t⁴ + 6t² + 1)`.
-/

namespace MikeVerification.Math
namespace Isogeny4Hom
open Isogeny2 Isogeny4

variable {F : Type*} [Field F]

/-- The data of a 4-isogeny step: `t = x(K)` with `Rel A t`, and a square root `s` of
`-t (t² + 1)/2`. -/
structure Data (A t s : F) : Prop where
  two : (2 : F) ≠ 0
  t0 : t ≠ 0
  t1 : t ^ 2 ≠ 1
  t2 : t ^ 2 + 1 ≠ 0
  rel : Rel A t
  s2 : 2 * s ^ 2 = -(t * (t ^ 2 + 1))

/-- **The data of a step from its kernel point.** If `K = (t, y₄)` satisfies `[2]K = (α, 0)` with
`α ≠ 0` (a point of order 4 not above `(0, 0)`) and `i² = -1`, then `t` and
`s = t (t² - 1)/(2 i y₄)` are the data of a 4-isogeny step. -/
theorem Data.of_two_nsmul [DecidableEq F] {A t y4 α i : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    {hK : (Mont A).toAffine.Nonsingular t y4} {hα : (Mont A).toAffine.Nonsingular α 0}
    (hα0 : α ≠ 0) (h2K : (2 : ℕ) • Point.some t y4 hK = Point.some α 0 hα) :
    Data A t (t * (t ^ 2 - 1) / (2 * i * y4)) := by
  obtain ⟨hrel, -, hy4, ht, ht1, ht2⟩ := rel_of_order_four h2 hα0 h2K
  have eK : y4 ^ 2 = t ^ 3 + A * t ^ 2 + 1 * t := (W_equation _ _ _ _).mp hK.1
  refine ⟨h2, ht, ht1, ht2, hrel, ?_⟩
  have hi0 : i ≠ 0 := fun h => by simp [h] at hi
  have hrel' : 2 * t * (t ^ 2 + 1) * A = -(t ^ 4 + 6 * t ^ 2 + 1) := hrel
  simp only [div_pow, mul_pow, hi]
  field_simp
  linear_combination 2 * (t ^ 2 + 1) * eK + t * hrel'

/-! ### The intermediate curves -/

/-- `x([2]K)`. -/
def α (t : F) : F := (t ^ 2 + 1) / (2 * t)
def a₁ (t : F) : F := (t ^ 4 + 1) / (t * (t ^ 2 + 1))
def b₁ (t : F) : F := (t ^ 2 - 1) ^ 2 / (4 * t ^ 2)
def a₂ (t : F) : F := -2 * a₁ t
def b₂ (t : F) : F := 4 * t ^ 2 / (t ^ 2 + 1) ^ 2
/-- The abscissa of the image of `K` under `ψ₂ ∘ τ_α`. -/
def β (t : F) : F := 2 * t ^ 3 / (t ^ 2 + 1)
def a₃ (t : F) : F := 2 * (2 * t ^ 4 - 1) / (t * (t ^ 2 + 1))
def b₃ (t : F) : F := 4 * t ^ 2 * (t ^ 2 - 1) / (t ^ 2 + 1)
def a₄ (t : F) : F := -2 * a₃ t
def b₄ (t : F) : F := 4 / (t ^ 2 * (t ^ 2 + 1) ^ 2)

theorem a₂_def (t : F) : a₂ t = -2 * a₁ t := rfl
theorem a₄_def (t : F) : a₄ t = -2 * a₃ t := rfl

variable {A t s : F}

theorem Data.four (hd : Data A t s) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero hd.two hd.two

theorem Data.A_eq (hd : Data A t s) : A = -(t ^ 4 + 6 * t ^ 2 + 1) / (2 * t * (t ^ 2 + 1)) := by
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hd.two hd.t0) hd.t2)]
  have h : 2 * t * (t ^ 2 + 1) * A = -(t ^ 4 + 6 * t ^ 2 + 1) := hd.rel
  linear_combination h

theorem Data.s0 (hd : Data A t s) : s ≠ 0 := by
  rintro rfl
  exact mul_ne_zero hd.t0 hd.t2 (by linear_combination hd.s2)

theorem Data.ell (hd : Data A t s) : Ell A 1 := by
  refine ⟨hd.two, ?_⟩
  have h : (1 : F) ^ 2 * (A ^ 2 - 4 * 1) = (t ^ 2 - 1) ^ 4 / (4 * t ^ 2 * (t ^ 2 + 1) ^ 2) := by
    have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
    rw [hd.A_eq]; field_simp; ring
  rw [h]
  exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hd.t1))
    (mul_ne_zero (mul_ne_zero hd.four (pow_ne_zero _ hd.t0))
      (pow_ne_zero _ hd.t2))

section Identities
variable (hd : Data A t s)
include hd

theorem root₁ : α t ^ 3 + A * α t ^ 2 + 1 * α t = 0 := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  rw [hd.A_eq, α]; field_simp; ring
theorem a₁_eq : a₁ t = A + 3 * α t := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  rw [hd.A_eq, α, a₁]; field_simp; ring
theorem b₁_eq : b₁ t = 3 * α t ^ 2 + 2 * A * α t + 1 := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  rw [hd.A_eq, α, b₁]; field_simp; ring
theorem b₂_eq : b₂ t = a₁ t ^ 2 - 4 * b₁ t := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  rw [b₂, a₁, b₁]; field_simp; ring
theorem root₂ : β t ^ 3 + a₂ t * β t ^ 2 + b₂ t * β t = 0 := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  rw [β, a₂, a₁, b₂]; field_simp; ring
theorem a₃_eq : a₃ t = a₂ t + 3 * β t := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  rw [a₃, a₂, a₁, β]; field_simp; ring
theorem b₃_eq : b₃ t = 3 * β t ^ 2 + 2 * a₂ t * β t + b₂ t := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  rw [b₃, β, a₂, a₁, b₂]; field_simp; ring
theorem b₄_eq : b₄ t = a₃ t ^ 2 - 4 * b₃ t := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  rw [b₄, a₃, b₃]; field_simp; ring
theorem coeff_eq : coeff t = s ^ 2 * a₄ t := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  have hs : s ^ 2 = -(t * (t ^ 2 + 1)) / 2 := by rw [eq_div_iff hd.two]; linear_combination hd.s2
  rw [coeff, hs, a₄, a₃]; field_simp; ring
theorem one_eq : (1 : F) = s ^ 4 * b₄ t := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  have hs : s ^ 4 = (t * (t ^ 2 + 1)) ^ 2 / 4 := by
    rw [eq_div_iff hd.four]
    linear_combination (2 * s ^ 2 - t * (t ^ 2 + 1)) * hd.s2
  rw [hs, b₄]; field_simp

end Identities

theorem ell₁ (hd : Data A t s) : Ell (a₁ t) (b₁ t) :=
  translate_ell hd.ell (root₁ hd) (a₁_eq hd) (b₁_eq hd)
theorem ell₂ (hd : Data A t s) : Ell (a₂ t) (b₂ t) :=
  velu_ell (ell₁ hd) (a₂_def t) (b₂_eq hd)
theorem ell₃ (hd : Data A t s) : Ell (a₃ t) (b₃ t) :=
  translate_ell (ell₂ hd) (root₂ hd) (a₃_eq hd) (b₃_eq hd)
theorem ell₄ (hd : Data A t s) : Ell (a₄ t) (b₄ t) :=
  velu_ell (ell₃ hd) (a₄_def t) (b₄_eq hd)

/-! ### The composite -/

section Hom
variable [DecidableEq F]

/-- The 4-isogeny `E_A → E_{A'}`, `A' = 4t⁴ - 2`, as a group homomorphism. -/
def iso4 (hd : Data A t s) : (Mont A).toAffine.Point →+ (Mont (coeff t)).toAffine.Point :=
  (scale (ell₄ hd) hd.s0 (coeff_eq hd) (one_eq hd)).comp <|
    (velu (ell₃ hd) (a₄_def t) (b₄_eq hd)).comp <|
      (translate (ell₂ hd) (root₂ hd) (a₃_eq hd) (b₃_eq hd)).comp <|
        (velu (ell₁ hd) (a₂_def t) (b₂_eq hd)).comp <|
          translate hd.ell (root₁ hd) (a₁_eq hd) (b₁_eq hd)

omit [DecidableEq F] in
theorem sub_α (hd : Data A t s) (x : F) : x - α t = -(t ^ 2 + 1 - 2 * t * x) / (2 * t) := by
  have := hd.t0; have := hd.two
  rw [α]; field_simp; ring

omit [DecidableEq F] in
/-- The abscissa after `τ_β ∘ ψ₂ ∘ τ_α`: it vanishes exactly at `x = t`. -/
theorem x₃_eq (hd : Data A t s) {x y : F} (hxy : y ^ 2 = x ^ 3 + A * x ^ 2 + 1 * x)
    (hx : t ^ 2 + 1 - 2 * t * x ≠ 0) :
    y ^ 2 / (x - α t) ^ 2 - β t = (x - t) ^ 2 / (x - α t) := by
  have := hd.t0; have := hd.t2; have := hd.two
  rw [hxy, hd.A_eq, β, sub_α hd]
  generalize hD : t ^ 2 + 1 - 2 * t * x = D at hx ⊢
  field_simp
  subst hD
  ring

omit [DecidableEq F] in
theorem phi_eq (hd : Data A t s) {x y : F} (hxy : y ^ 2 = x ^ 3 + A * x ^ 2 + 1 * x)
    (hx : t ^ 2 + 1 - 2 * t * x ≠ 0) (hxt : x - t ≠ 0) :
    s ^ 2 * ((y * (b₁ t - (x - α t) ^ 2) / (x - α t) ^ 2) ^ 2 /
      (y ^ 2 / (x - α t) ^ 2 - β t) ^ 2) = phi t x := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  have hs : s ^ 2 = -(t * (t ^ 2 + 1)) / 2 := by rw [eq_div_iff hd.two]; linear_combination hd.s2
  rw [x₃_eq hd hxy hx, div_pow, mul_pow, hxy, hs, hd.A_eq, b₁, phi, num, den, sub_α hd]
  generalize hD : t ^ 2 + 1 - 2 * t * x = D at hx ⊢
  field_simp
  subst hD
  ring

omit [DecidableEq F] in
theorem α_sub (hd : Data A t s) {x : F} : x - α t ≠ 0 ↔ t ^ 2 + 1 - 2 * t * x ≠ 0 := by
  rw [sub_α hd, div_ne_zero_iff, neg_ne_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, mul_ne_zero hd.two hd.t0⟩⟩

omit [DecidableEq F] in
theorem den_ne_zero_iff {x : F} :
    den t x ≠ 0 ↔ t ^ 2 + 1 - 2 * t * x ≠ 0 ∧ x - t ≠ 0 := by
  rw [den, mul_ne_zero_iff, pow_ne_zero_iff two_ne_zero]

/-- **Off the kernel, the 4-isogeny is `x ↦ φ(x)`.** -/
theorem iso4_some (hd : Data A t s) {x y : F} (h : (Mont A).toAffine.Nonsingular x y)
    (hden : den t x ≠ 0) : ∃ Y h', iso4 hd (.some x y h) = .some (phi t x) Y h' := by
  obtain ⟨hb, hxt⟩ := den_ne_zero_iff.mp hden
  have hx := (α_sub hd).mpr hb
  have hxy := eq_of_nonsingular h
  simp only [iso4, AddMonoidHom.coe_comp, Function.comp_apply]
  obtain ⟨h₁, e₁⟩ := translate_some hd.ell (root₁ hd) (a₁_eq hd) (b₁_eq hd) h
  rw [e₁]
  obtain ⟨h₂, e₂⟩ := velu_some (ell₁ hd) (a₂_def t) (b₂_eq hd) h₁ hx
  rw [e₂]
  obtain ⟨h₃, e₃⟩ := translate_some (ell₂ hd) (root₂ hd) (a₃_eq hd) (b₃_eq hd) h₂
  rw [e₃]
  have hx₃ : y ^ 2 / (x - α t) ^ 2 - β t ≠ 0 := by
    rw [x₃_eq hd hxy hb]; exact div_ne_zero (pow_ne_zero _ hxt) hx
  obtain ⟨h₄, e₄⟩ := velu_some (ell₃ hd) (a₄_def t) (b₄_eq hd) h₃ hx₃
  rw [e₄]
  obtain ⟨h₅, e₅⟩ := scale_some (ell₄ hd) hd.s0 (coeff_eq hd) (one_eq hd) h₄
  rw [e₅]
  have e := phi_eq hd hxy hb hxt
  exact ⟨_, by rw [← e]; exact h₅, some_congr e rfl⟩

/-- **The kernel.** A point `(x, y)` maps to `0` exactly when `den t x = 0`, i.e. `x = t` or
`x = α = x([2]K)`. -/
theorem iso4_eq_zero_iff (hd : Data A t s) {x y : F} (h : (Mont A).toAffine.Nonsingular x y) :
    iso4 hd (.some x y h) = 0 ↔ den t x = 0 := by
  constructor
  · intro h0
    by_contra hden
    obtain ⟨Y, h', e⟩ := iso4_some hd h hden
    rw [e] at h0
    exact Point.some_ne_zero h' h0
  · intro hden
    have hxy := eq_of_nonsingular h
    simp only [iso4, AddMonoidHom.coe_comp, Function.comp_apply]
    obtain ⟨h₁, e₁⟩ := translate_some hd.ell (root₁ hd) (a₁_eq hd) (b₁_eq hd) h
    rw [e₁]
    by_cases hx : x - α t = 0
    · rw [velu_some_zero (ell₁ hd) (a₂_def t) (b₂_eq hd) h₁ hx, map_zero, map_zero, map_zero]
    · have hxt : x - t = 0 := by
        by_contra hxt
        exact den_ne_zero_iff.mpr ⟨(α_sub hd).mp hx, hxt⟩ hden
      obtain ⟨h₂, e₂⟩ := velu_some (ell₁ hd) (a₂_def t) (b₂_eq hd) h₁ hx
      rw [e₂]
      obtain ⟨h₃, e₃⟩ := translate_some (ell₂ hd) (root₂ hd) (a₃_eq hd) (b₃_eq hd) h₂
      rw [e₃, velu_some_zero (ell₃ hd) (a₄_def t) (b₄_eq hd) h₃
        (by rw [x₃_eq hd hxy ((α_sub hd).mp hx), hxt]; ring), map_zero]

/-! ### The kernel is `⟨K⟩` -/

omit [DecidableEq F] in
theorem α_nonsingular (hd : Data A t s) : (Mont A).toAffine.Nonsingular (α t) 0 :=
  hd.ell.nonsingular (by linear_combination -(root₁ hd))

/-- `[2]K = (α, 0)` for `K = (t, y₄)`. -/
theorem two_nsmul_K (hd : Data A t s) {y4 : F} (hK : (Mont A).toAffine.Nonsingular t y4) :
    (2 : ℕ) • Point.some t y4 hK = Point.some (α t) 0 (α_nonsingular hd) := by
  have := hd.t0; have := hd.t2; have := hd.two; have := hd.four
  have : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hd.t1
  have eK := eq_of_nonsingular hK
  have hy4 : y4 ^ 2 = (t * (t ^ 2 - 1) ^ 2) / (2 * (t ^ 2 + 1)) := by
    rw [eK, hd.A_eq]; field_simp; ring
  have hy0 : y4 ≠ 0 := by
    rintro rfl
    have h0 : t * (t ^ 2 - 1) ^ 2 = 0 := by
      rw [zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hy4
      exact hy4.resolve_right (mul_ne_zero hd.two hd.t2)
    exact mul_ne_zero hd.t0 (pow_ne_zero _ (sub_ne_zero.mpr hd.t1)) h0
  have hneg : y4 ≠ (Mont A).toAffine.negY t y4 := by
    rw [negY_W]; intro h'
    exact hy0 ((mul_eq_zero.mp (show 2 * y4 = 0 by linear_combination h')).resolve_left hd.two)
  have h2y : y4 - -y4 ≠ 0 := by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero hd.two hy0
  rw [two_nsmul, Point.add_some (fun h' => hneg h'.2)]
  have hl : (Mont A).toAffine.slope t t y4 y4 = (3 * t ^ 2 + 2 * A * t + 1) / (2 * y4) := by
    rw [Affine.slope_of_Y_ne rfl hneg]
    simp only [W_a₁, W_a₂, W_a₄, zero_mul, sub_zero, negY_W, sub_neg_eq_add, ← two_mul]
  have hx : (Mont A).toAffine.addX t t ((Mont A).toAffine.slope t t y4 y4) = α t := by
    simp only [Affine.addX, hl, W_a₁, W_a₂, zero_mul, add_zero, div_pow, mul_pow, hy4]
    rw [hd.A_eq, α]; field_simp; ring
  refine some_congr hx ?_
  rw [Affine.addY, negY_W, Affine.negAddY, hx, hl, neg_eq_zero, div_mul_eq_mul_div,
    div_add' _ _ _ (mul_ne_zero hd.two hy0), div_eq_zero_iff]
  left
  rw [show y4 * (2 * y4) = 2 * y4 ^ 2 by ring, hy4, hd.A_eq, α]
  field_simp
  ring

/-- **The kernel of the 4-isogeny is `⟨K⟩`**, for `K = (t, y₄)`. -/
theorem ker_iso4 (hd : Data A t s) {y4 : F} (hK : (Mont A).toAffine.Nonsingular t y4) :
    (iso4 hd).ker = AddSubgroup.zmultiples (Point.some t y4 hK) := by
  apply le_antisymm
  · intro P hP
    rw [AddMonoidHom.mem_ker] at hP
    rcases P with _ | ⟨x, y, h⟩
    · exact zero_mem _
    have hden := (iso4_eq_zero_iff hd h).mp hP
    have hxy := eq_of_nonsingular h
    have eK := eq_of_nonsingular hK
    rw [den, mul_eq_zero] at hden
    rw [AddSubgroup.mem_zmultiples_iff]
    rcases hden with hb | ht
    · -- `x = α`, so `P = (α, 0) = [2]K`
      have hx : x = α t := by
        rw [α, eq_div_iff (mul_ne_zero hd.two hd.t0)]; linear_combination -hb
      subst hx
      have hy : y = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by rw [hxy]; linear_combination root₁ hd)
      subst hy
      exact ⟨2, by rw [two_zsmul, ← two_nsmul, two_nsmul_K hd hK]⟩
    · -- `x = t`, so `P = ±K`
      have hx : x = t := by
        have := pow_eq_zero_iff two_ne_zero |>.mp ht; linear_combination this
      subst hx
      have : (y - y4) * (y + y4) = 0 := by linear_combination hxy - eK
      rcases mul_eq_zero.mp this with h' | h'
      · exact ⟨1, by rw [one_zsmul]; exact some_congr rfl (by linear_combination -h')⟩
      · refine ⟨-1, ?_⟩
        rw [neg_one_zsmul, Point.neg_some]
        exact some_congr rfl (by rw [negY_W]; linear_combination -h')
  · rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker, iso4_eq_zero_iff hd hK, den]
    ring

end Hom

end Isogeny4Hom
end MikeVerification.Math
