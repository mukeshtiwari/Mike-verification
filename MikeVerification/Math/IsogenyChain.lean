import MikeVerification.Math.Isogeny4
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# The 4-isogeny chain of KeyGen, on abscissae

`Math.Isogeny4` treats one 4-isogeny. KeyGen composes `e/2` of them, and each step needs a
kernel generator of exact order 4 whose double is not `(0, 0)`. This file proves that this
precondition propagates along the chain. Everything is stated on abscissae, so that it applies
verbatim to the `x`-only arithmetic of `Impl.XOnly` (and to points of the quadratic twist).

* `dbl A x` is the abscissa of `[2](x, y)` on `E_A` (`addX_eq_dbl`).
* `Ord A n x`: `x` is the abscissa of a point of exact order `2ⁿ` whose multiple of order 2 is
  not `(0, 0)`, expressed with `dbl`. For the abscissa of a point `P` of Mathlib's group
  `E_A(F)` this says exactly that `P` has order `2ⁿ` and `[2ⁿ⁻¹]P ≠ (0, 0)` (`ord_iff`).
* `phi_dbl` (**the 4-isogeny commutes with doubling**): `φ(x([2]P)) = x([2]φ(P))`, a rational
  function identity that holds as soon as `A` and the kernel abscissa `t` satisfy `Rel A t`.
* `ord_phi` (**the order drops by 4**): if `x` has order `2^(n+3)` and `[2^(n+1)]x = t`, then
  `φ(x)` has order `2^(n+1)` on the codomain, again not above `(0, 0)`.
* `chain`: the reference chain, which computes each kernel by repeated doubling; `Ord.chain`
  shows that all its steps are well defined, and `chain_isElliptic` that its codomain is an
  elliptic curve.

`Refine.IsogenyChain` proves that the executable chain, which follows a balanced strategy with a
stack of intermediate points, computes `chain`.
-/

namespace MikeVerification.Math
namespace Isogeny4
variable {F : Type*} [Field F]

/-- Abscissa of `[2](x, y)` on `y² = x³ + A x² + x`. -/
def dbl (A x : F) : F := (x ^ 2 - 1) ^ 2 / (4 * (x * (x ^ 2 + A * x + 1)))

/-- `Ord A n x`: `x` is the abscissa of a point of exact order `2ⁿ` on `E_A` whose multiple of
order 2 is not `(0, 0)`. -/
def Ord (A : F) : ℕ → F → Prop
  | 0, _ => False
  | 1, x => x ≠ 0 ∧ x ^ 2 + A * x + 1 = 0
  | n + 2, x => x * (x ^ 2 + A * x + 1) ≠ 0 ∧ Ord A (n + 1) (dbl A x)

theorem ord_one {A x : F} : Ord A 1 x ↔ x ≠ 0 ∧ x ^ 2 + A * x + 1 = 0 := Iff.rfl

theorem ord_succ_succ {A x : F} {n : ℕ} :
    Ord A (n + 2) x ↔ x * (x ^ 2 + A * x + 1) ≠ 0 ∧ Ord A (n + 1) (dbl A x) := Iff.rfl

theorem Ord.pos {A x : F} : ∀ {n : ℕ}, Ord A n x → 1 ≤ n
  | 0, h => h.elim
  | _ + 1, _ => Nat.le_add_left _ _

theorem Ord.ne_zero {A x : F} : ∀ {n : ℕ}, Ord A n x → x ≠ 0
  | 1, h => h.1
  | _ + 2, h => left_ne_zero_of_mul h.1

/-- The order is unique. -/
theorem Ord.unique {A : F} : ∀ {m n : ℕ} {x : F}, Ord A m x → Ord A n x → m = n
  | 0, _, _, h, _ => h.elim
  | _, 0, _, _, h => h.elim
  | 1, 1, _, _, _ => rfl
  | 1, _ + 2, _, h, h' => absurd h.2 (right_ne_zero_of_mul h'.1)
  | _ + 2, 1, _, h, h' => absurd h'.2 (right_ne_zero_of_mul h.1)
  | m + 2, n + 2, _, h, h' => by have := Ord.unique h.2 h'.2; omega

/-- Doubling `m` times lowers the order by `m`. -/
theorem Ord.iterate {A : F} {n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) {x : F}, Ord A (n + m) x → Ord A n ((dbl A)^[m] x)
  | 0, _, h => h
  | m + 1, x, h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Function.iterate_succ_apply]
    refine Ord.iterate (by omega) m ?_
    have h' : Ord A (k + m + 2) x := by convert h using 1; omega
    have := h'.2
    convert this using 1; omega

theorem dbl_div (A a b : F) (hb : b ≠ 0) :
    dbl A (a / b) = (a ^ 2 - b ^ 2) ^ 2 / (4 * (a * b * (a ^ 2 + A * a * b + b ^ 2))) := by
  have e1 : (a / b) ^ 2 - 1 = (a ^ 2 - b ^ 2) / b ^ 2 := by field_simp
  have e2 : 4 * (a / b * ((a / b) ^ 2 + A * (a / b) + 1)) =
      4 * (a * b * (a ^ 2 + A * a * b + b ^ 2)) / b ^ 4 := by field_simp
  rw [dbl, e1, e2, div_pow, div_div_div_eq, ← pow_mul,
    show b ^ (2 * 2) * (4 * (a * b * (a ^ 2 + A * a * b + b ^ 2))) =
      4 * (a * b * (a ^ 2 + A * a * b + b ^ 2)) * b ^ 4 by ring,
    mul_div_mul_right _ _ (pow_ne_zero 4 hb)]

theorem phi_div (t a b : F) (hb : b ≠ 0) :
    phi t (a / b) = a * (a * (t ^ 2 + 1) - 2 * t * b) * (a * t - b) ^ 2 /
      (b * ((b * (t ^ 2 + 1) - 2 * t * a) * (a - t * b) ^ 2)) := by
  have e1 : num t (a / b) = a * (a * (t ^ 2 + 1) - 2 * t * b) * (a * t - b) ^ 2 / b ^ 4 := by
    rw [num]; field_simp
  have e2 : den t (a / b) = (b * (t ^ 2 + 1) - 2 * t * a) * (a - t * b) ^ 2 / b ^ 3 := by
    rw [den]; field_simp
  rw [phi, e1, e2, div_div_div_eq,
    show b ^ 4 * ((b * (t ^ 2 + 1) - 2 * t * a) * (a - t * b) ^ 2) =
      b * ((b * (t ^ 2 + 1) - 2 * t * a) * (a - t * b) ^ 2) * b ^ 3 by ring,
    mul_div_mul_right _ _ (pow_ne_zero 3 hb)]

theorem num_sq_add (t x : F) :
    num t x ^ 2 + coeff t * num t x * den t x + den t x ^ 2 = t ^ 4 * G t x ^ 2 := by
  simp only [num, den, coeff, G]; ring

/-- Under `Rel A t`, `x² + A x + 1` factors. -/
theorem rel_factor {A t : F} (hrel : Rel A t) (x : F) :
    2 * t * (t ^ 2 + 1) * (x ^ 2 + A * x + 1) =
      (2 * t * x - t ^ 2 - 1) * ((t ^ 2 + 1) * x - 2 * t) := by
  rw [Rel] at hrel; linear_combination x * hrel

theorem G_eq {A t : F} (hrel : Rel A t) (x : F) :
    G t x = (t ^ 2 + 1) * ((x ^ 2 - 1) ^ 2 - t * (4 * (x * (x ^ 2 + A * x + 1)))) := by
  rw [Rel] at hrel; simp only [G]; linear_combination (2 * x ^ 2) * hrel

/-- `G t x = 0` iff `[2](x, ·) = ±K`. -/
theorem G_eq_zero_iff {A t x : F} (hrel : Rel A t) (ht2 : t ^ 2 + 1 ≠ 0) (h2 : (2 : F) ≠ 0)
    (hx : x * (x ^ 2 + A * x + 1) ≠ 0) : G t x = 0 ↔ dbl A x = t := by
  have h4 : (4 : F) * (x * (x ^ 2 + A * x + 1)) ≠ 0 := by
    refine mul_ne_zero ?_ hx
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [G_eq hrel, mul_eq_zero, or_iff_right ht2, dbl, div_eq_iff h4, sub_eq_zero]

/-- **The 4-isogeny commutes with doubling**: `φ([2]P) = [2]φ(P)` on abscissae. -/
theorem phi_dbl {A t x : F} (h2 : (2 : F) ≠ 0) (hrel : Rel A t) (ht : t ≠ 0)
    (ht2 : t ^ 2 + 1 ≠ 0) (hN : num t x ≠ 0) (hD : den t x ≠ 0) (hG : G t x ≠ 0) :
    phi t (dbl A x) = dbl (coeff t) (phi t x) := by
  have hf := rel_factor hrel x
  set B := 2 * t * x - t ^ 2 - 1 with hB
  set C := (t ^ 2 + 1) * x - 2 * t with hC
  have hNe : num t x = x * C * (x * t - 1) ^ 2 := by rw [num, hC]; ring
  have hDe : den t x = -(B * (x - t) ^ 2) := by rw [den, hB]; ring
  have hx0 : x ≠ 0 := by rw [hNe] at hN; exact left_ne_zero_of_mul (left_ne_zero_of_mul hN)
  have hC0 : C ≠ 0 := by rw [hNe] at hN; exact right_ne_zero_of_mul (left_ne_zero_of_mul hN)
  have hxt : x * t - 1 ≠ 0 := by
    rw [hNe] at hN; exact fun h => right_ne_zero_of_mul hN (by rw [h]; ring)
  have hB0 : B ≠ 0 := by
    rw [hDe] at hD; exact left_ne_zero_of_mul (neg_ne_zero.mp hD)
  have hxt' : x - t ≠ 0 := by
    rw [hDe] at hD; exact fun h => right_ne_zero_of_mul (neg_ne_zero.mp hD) (by rw [h]; ring)
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hb : 2 * x * B * C ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hx0) hB0) hC0
  have hc : 2 * t * (t ^ 2 + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h2 ht) ht2
  have hq : x ^ 2 + A * x + 1 ≠ 0 := by
    intro h; rw [h, mul_zero] at hf; exact mul_ne_zero hB0 hC0 hf.symm
  -- `[2]x` with `A` eliminated
  have hd : dbl A x = t * (t ^ 2 + 1) * (x ^ 2 - 1) ^ 2 / (2 * x * B * C) := by
    rw [dbl, div_eq_div_iff (mul_ne_zero h4 (mul_ne_zero hx0 hq)) hb]
    linear_combination (-(2 * x * (x ^ 2 - 1) ^ 2)) * hf
  set Q := (t ^ 2 + 1) * (x ^ 2 + 1) - 4 * t * x with hQ
  have hS : num t x + den t x = t ^ 2 * (t ^ 2 + 1) * (x ^ 2 - 1) ^ 2 - 2 * x * B * C := by
    rw [num, den, hB, hC]; ring
  have hM : num t x - den t x = t ^ 2 * (x ^ 2 - 1) * Q := by rw [num, den, hQ]; ring
  have hGe : G t x = (t ^ 2 + 1) * (x ^ 2 - 1) ^ 2 - 2 * x * B * C := by rw [G, hB, hC]; ring
  set S := num t x + den t x with hSdef
  set g := G t x with hg
  have p1 : t * (t ^ 2 + 1) * (x ^ 2 - 1) ^ 2 * (t ^ 2 + 1) - 2 * t * (2 * x * B * C) =
      t * Q ^ 2 := by rw [hB, hC, hQ]; ring
  have p2 : t * (t ^ 2 + 1) * (x ^ 2 - 1) ^ 2 * t - 2 * x * B * C = S := by rw [hS]; ring
  have p3 : 2 * x * B * C * (t ^ 2 + 1) - 2 * t * (t * (t ^ 2 + 1) * (x ^ 2 - 1) ^ 2) =
      -(2 * (t ^ 2 + 1) * (x - t) ^ 2 * (x * t - 1) ^ 2) := by rw [hB, hC]; ring
  have p4 : t * (t ^ 2 + 1) * (x ^ 2 - 1) ^ 2 - t * (2 * x * B * C) = t * g := by rw [hGe]; ring
  have r1 : num t x ^ 2 - den t x ^ 2 = t ^ 2 * (x ^ 2 - 1) * Q * S := by
    rw [← hM, hSdef]; ring
  rw [hd, phi_div _ _ _ hb, p1, p2, p3, p4, phi, dbl_div _ _ _ hD, num_sq_add, r1, ← hg,
    div_eq_div_iff]
  · rw [hNe, hDe]; ring
  · refine mul_ne_zero hb (mul_ne_zero (neg_ne_zero.mpr ?_) (pow_ne_zero _ (mul_ne_zero ht hG)))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht2) (pow_ne_zero _ hxt')) (pow_ne_zero _ hxt)
  · exact mul_ne_zero h4 (mul_ne_zero (mul_ne_zero hN hD)
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hG)))

/-! ### Points of order 4, on abscissae -/

/-- An abscissa of order 4 determines the curve. -/
theorem Ord.rel (h2 : (2 : F) ≠ 0) {A t : F} (h : Ord A 2 t) :
    Rel A t ∧ 2 * dbl A t * t = t ^ 2 + 1 ∧ t ≠ 0 ∧ t ^ 2 ≠ 1 ∧ t ^ 2 + 1 ≠ 0 := by
  obtain ⟨hts, hα0, hα2⟩ := h
  have h4' : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  refine rel_core h2 hα0 hα2 hts ?_
  have := div_mul_cancel₀ ((t ^ 2 - 1) ^ 2) (mul_ne_zero h4' hts)
  rw [dbl]; linear_combination this

/-- `x ↦ 1/x` is translation by `(0, 0)`, which doubling kills. -/
theorem dbl_inv {A x t : F} (h : x * t = 1) : dbl A x = dbl A t := by
  have ht : t ≠ 0 := right_ne_zero_of_mul_eq_one h
  rw [eq_one_div_of_mul_eq_one_left h, dbl_div _ _ _ ht, dbl]
  congr 1 <;> ring

/-- Points of order at least 8 are outside the kernel, and are not sent to `(0, 0)`. -/
theorem num_den_ne_zero (h2 : (2 : F) ≠ 0) {A t x : F} {m : ℕ} (ht : Ord A 2 t)
    (hx : Ord A (m + 3) x) : num t x ≠ 0 ∧ den t x ≠ 0 := by
  obtain ⟨hrel, -, ht0, -, ht2⟩ := ht.rel h2
  have hf := rel_factor hrel x
  have hq := hx.1
  have hBC : (2 * t * x - t ^ 2 - 1) * ((t ^ 2 + 1) * x - 2 * t) ≠ 0 := by
    rw [← hf]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht0) ht2) (right_ne_zero_of_mul hq)
  have hxt : x - t ≠ 0 := by
    intro h
    have := Ord.unique hx (by rwa [← sub_eq_zero.mp h] at ht)
    omega
  have hxt' : x * t - 1 ≠ 0 := by
    intro h
    have h' := hx.2
    rw [dbl_inv (A := A) (sub_eq_zero.mp h)] at h'
    have h1 : Ord A 1 (dbl A t) := ht.2
    have : m + 2 = 1 := Ord.unique h' h1
    omega
  refine ⟨?_, ?_⟩
  · rw [show num t x = x * ((t ^ 2 + 1) * x - 2 * t) * (x * t - 1) ^ 2 by rw [num]; ring]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hBC))
      (pow_ne_zero _ hxt')
  · rw [show den t x = -((2 * t * x - t ^ 2 - 1) * (x - t) ^ 2) by rw [den]; ring]
    exact neg_ne_zero.mpr (mul_ne_zero (left_ne_zero_of_mul hBC) (pow_ne_zero _ hxt))

/-- **The 4-isogeny lowers the order by 4, on abscissae.** If `x` has order `2^(n+3)` and
`[2^(n+1)]x = t` is the kernel generator, then `φ(x)` has order `2^(n+1)` on the codomain, and
the point of order 2 below it is not `(0, 0)`. -/
theorem ord_phi (h2 : (2 : F) ≠ 0) {A t : F} (ht : Ord A 2 t) :
    ∀ (n : ℕ) {x : F}, Ord A (n + 3) x → (dbl A)^[n + 1] x = t →
      Ord (coeff t) (n + 1) (phi t x)
  | 0, x, hx, hdt => by
    obtain ⟨hrel, -, ht0, -, ht2⟩ := ht.rel h2
    obtain ⟨hN, hD⟩ := num_den_ne_zero h2 ht hx
    have hG : G t x = 0 := (G_eq_zero_iff hrel ht2 h2 hx.1).mpr hdt
    refine ⟨div_ne_zero hN hD, ?_⟩
    have := num_sq_add t x
    rw [hG] at this
    rw [phi]; field_simp; linear_combination this
  | n + 1, x, hx, hdt => by
    obtain ⟨hrel, -, ht0, -, ht2⟩ := ht.rel h2
    obtain ⟨hN, hD⟩ := num_den_ne_zero h2 ht hx
    have hG : G t x ≠ 0 := by
      intro h
      have h' := hx.2
      rw [(G_eq_zero_iff hrel ht2 h2 hx.1).mp h] at h'
      have := Ord.unique h' ht
      omega
    refine ⟨?_, ?_⟩
    · have : phi t x * (phi t x ^ 2 + coeff t * phi t x + 1) =
          num t x * (t ^ 4 * G t x ^ 2) / den t x ^ 3 := by
        rw [← num_sq_add, phi]; field_simp
      rw [this]
      exact div_ne_zero (mul_ne_zero hN (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hG)))
        (pow_ne_zero _ hD)
    · rw [← phi_dbl h2 hrel ht0 ht2 hN hD hG]
      exact ord_phi h2 ht n hx.2 (by rwa [Function.iterate_succ_apply] at hdt)

/-- The 4-isogeny commutes with `[2ᵐ]`, on points of order at least `2^(m+3)`. -/
theorem phi_iterate (h2 : (2 : F) ≠ 0) {A t : F} (ht : Ord A 2 t) :
    ∀ (m : ℕ) {k : ℕ} {x : F}, Ord A (k + m + 3) x →
      phi t ((dbl A)^[m] x) = (dbl (coeff t))^[m] (phi t x)
  | 0, _, _, _ => rfl
  | m + 1, k, x, hx => by
    obtain ⟨hrel, -, ht0, -, ht2⟩ := ht.rel h2
    have hx' : Ord A (k + m + 1 + 3) x := hx
    obtain ⟨hN, hD⟩ := num_den_ne_zero h2 ht hx'
    have hG : G t x ≠ 0 := by
      intro h
      have h' := hx'.2
      rw [(G_eq_zero_iff hrel ht2 h2 hx'.1).mp h] at h'
      have := Ord.unique h' ht
      omega
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← phi_dbl h2 hrel ht0 ht2 hN hD hG]
    exact phi_iterate h2 ht m (k := k) hx'.2

/-! ### The reference chain -/

/-- One 4-isogeny step on `(A, x)`, for `x` of order `2^(n+2)`: the quotient of `E_A` by the
subgroup of order 4 generated by `t = [2ⁿ]x`, with the image of `x`. -/
def step (n : ℕ) (Ax : F × F) : F × F :=
  (coeff ((dbl Ax.1)^[n] Ax.2), phi ((dbl Ax.1)^[n] Ax.2) Ax.2)

/-- The `4ᵏ`-isogeny as `k` steps, for `x` of order `2^(2k+2)`, each kernel computed by repeated
doubling: the specification of `Impl.XOnly.fourIsogenyChain`. Returns the codomain coefficient
and the image of `x`, of order 4. -/
def chain : ℕ → F × F → F × F
  | 0, Ax => Ax
  | k + 1, Ax => chain k (step (2 * k + 2) Ax)

theorem Ord.step (h2 : (2 : F) ≠ 0) {A x : F} {n : ℕ} (hx : Ord A (n + 4) x) :
    Ord (step (n + 2) (A, x)).1 (n + 2) (step (n + 2) (A, x)).2 := by
  have ht : Ord A 2 ((dbl A)^[n + 2] x) := Ord.iterate (by norm_num) (n + 2) (by rw [show 2 + (n + 2) = n + 4 by omega]; exact hx)
  exact ord_phi h2 ht (n + 1) hx rfl

/-- Every step of the reference chain is a 4-isogeny with kernel of exact order 4 not above
`(0, 0)`; the final point has order 4. -/
theorem Ord.chain (h2 : (2 : F) ≠ 0) :
    ∀ (k : ℕ) {A x : F}, Ord A (2 * k + 2) x → Ord (chain k (A, x)).1 2 (chain k (A, x)).2
  | 0, _, _, h => h
  | k + 1, A, x, h => by
    have h' : Ord A (2 * k + 4) x := h
    exact Ord.chain h2 k (Ord.step h2 h')

/-- The codomain of the reference chain is an elliptic curve. -/
theorem chain_isElliptic (h2 : (2 : F) ≠ 0) :
    ∀ (k : ℕ) {A x : F}, Ord A (2 * k + 4) x → (Mont (chain (k + 1) (A, x)).1).IsElliptic
  | 0, A, x, h => by
    have ht : Ord A 2 ((dbl A)^[2] x) := Ord.iterate (by norm_num) 2 h
    obtain ⟨-, -, ht0, ht1, ht2⟩ := ht.rel h2
    exact coeff_isElliptic h2 ht0 ht1 ht2
  | k + 1, A, x, h => by
    have h' : Ord A (2 * k + 2 + 4) x := h
    exact chain_isElliptic h2 k (Ord.step h2 h')

/-! ### Abscissae of points of Mathlib's group -/

section Point
variable [DecidableEq F]

/-- `dbl` is the abscissa of `[2](x, y)` in Mathlib's group law. -/
theorem addX_eq_dbl (h2 : (2 : F) ≠ 0) {A x y : F} (h : (Mont A).toAffine.Equation x y)
    (hy : y ≠ 0) :
    (Mont A).toAffine.addX x x ((Mont A).toAffine.slope x x y y) = dbl A x := by
  rw [W_equation] at h
  have hneg : y ≠ (Mont A).toAffine.negY x y := by
    simp only [Affine.negY, W_a₁, W_a₃, zero_mul, sub_zero]
    intro h'; apply hy
    have : 2 * y = 0 := by linear_combination h'
    exact (mul_eq_zero.mp this).resolve_left h2
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hq : x * (x ^ 2 + A * x + 1) = y ^ 2 := by rw [h]; ring
  rw [Affine.slope_of_Y_ne rfl hneg, dbl, hq,
    eq_div_iff (mul_ne_zero h4 (pow_ne_zero _ hy))]
  simp only [Affine.addX, Affine.negY, W_a₁, W_a₂, W_a₃, W_a₄, zero_mul, sub_zero, add_zero]
  set d := y - -y with hd
  have hd0 : d ≠ 0 := by
    rw [hd, sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hy
  set N := 3 * x ^ 2 + 2 * A * x + 1 with hN
  set ℓ := N / d with hℓ
  have hl : ℓ ^ 2 * d ^ 2 = N ^ 2 := by rw [hℓ]; field_simp
  have hd2 : d ^ 2 = 4 * y ^ 2 := by rw [hd]; ring
  linear_combination hl - ℓ ^ 2 * hd2 - 4 * (A + 2 * x) * h

/-- **Points of order `2^(n+1)` have abscissa of order `2^(n+1)`.** If `P` has exact order
`2^(n+1)` in Mathlib's group `E_A(F)` and the point `[2ⁿ]P` of order 2 is not `(0, 0)`, then
`Ord A (n + 1) x(P)`. -/
theorem ord_of_addOrderOf (h2 : (2 : F) ≠ 0) {A : F} :
    ∀ (n : ℕ) (P : (Mont A).toAffine.Point), addOrderOf P = 2 ^ (n + 1) →
      (∀ y h, (2 ^ n) • P ≠ Point.some 0 y h) →
      ∃ x y h, P = Point.some x y h ∧ Ord A (n + 1) x
  | n, .zero, ho, _ => by
    rw [show (Point.zero : (Mont A).toAffine.Point) = 0 from rfl, addOrderOf_zero] at ho
    have : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
    omega
  | 0, .some x y h, ho, hne => by
    refine ⟨x, y, h, rfl, ?_⟩
    have eq := (W_equation _ _ _ _).mp h.1
    have hy : y = 0 := by
      by_contra hy
      have hnot : ¬(x = x ∧ y = (Mont A).toAffine.negY x y) := by
        rintro ⟨-, h'⟩
        simp only [Affine.negY, W_a₁, W_a₃, zero_mul, sub_zero] at h'
        have : 2 * y = 0 := by linear_combination h'
        exact hy ((mul_eq_zero.mp this).resolve_left h2)
      have h0 := addOrderOf_nsmul_eq_zero (Point.some x y h)
      rw [ho, pow_one, two_nsmul, Point.add_some hnot] at h0
      exact absurd h0 (by simp)
    subst hy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne 0 h (by simp)
    refine ⟨hx, ?_⟩
    have : x * (x ^ 2 + A * x + 1) = 0 := by linear_combination -eq
    exact (mul_eq_zero.mp this).resolve_left hx
  | n + 1, .some x y h, ho, hne => by
    have eq := (W_equation _ _ _ _).mp h.1
    have hy : y ≠ 0 := by
      rintro rfl
      have h0 : (2 : ℕ) • Point.some x 0 h = 0 := by
        rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by simp [Affine.negY])
      have := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [ho] at this
      have := Nat.le_of_dvd (by norm_num) this
      have : 2 ^ 2 ≤ 2 ^ (n + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hnot : ¬(x = x ∧ y = (Mont A).toAffine.negY x y) := by
      rintro ⟨-, h'⟩
      simp only [Affine.negY, W_a₁, W_a₃, zero_mul, sub_zero] at h'
      have : 2 * y = 0 := by linear_combination h'
      exact hy ((mul_eq_zero.mp this).resolve_left h2)
    have ho' : addOrderOf ((2 : ℕ) • Point.some x y h) = 2 ^ (n + 1) := by
      rw [addOrderOf_nsmul_of_dvd (by norm_num) (by rw [ho]; exact Dvd.intro_left _ rfl), ho,
        pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    obtain ⟨x', y', h', e, hord⟩ := ord_of_addOrderOf h2 n _ ho' (fun y' h' => by
      rw [← mul_smul, ← pow_succ]; exact hne y' h')
    refine ⟨x, y, h, rfl, ?_, ?_⟩
    · rw [show x * (x ^ 2 + A * x + 1) = y ^ 2 by rw [eq]; ring]
      exact pow_ne_zero _ hy
    · rw [two_nsmul, Point.add_some hnot, Point.some.injEq] at e
      rw [← addX_eq_dbl h2 h.1 hy, e.1]
      exact hord

/-- The double of a point with `y ≠ 0`, with its abscissa in terms of `dbl`. -/
theorem two_nsmul_some (h2 : (2 : F) ≠ 0) {A x y : F} (h : (Mont A).toAffine.Nonsingular x y)
    (hy : y ≠ 0) : ∃ y' h', (2 : ℕ) • Point.some x y h = Point.some (dbl A x) y' h' := by
  have hnot : ¬(x = x ∧ y = (Mont A).toAffine.negY x y) := by
    rintro ⟨-, h'⟩
    simp only [Affine.negY, W_a₁, W_a₃, zero_mul, sub_zero] at h'
    have : 2 * y = 0 := by linear_combination h'
    exact hy ((mul_eq_zero.mp this).resolve_left h2)
  obtain ⟨x2, y2, h2', e2, hx2⟩ : ∃ x2 y2 h2', (2 : ℕ) • Point.some x y h = Point.some x2 y2 h2' ∧
      x2 = dbl A x :=
    ⟨_, _, _, by rw [two_nsmul, Point.add_some hnot], addX_eq_dbl h2 h.1 hy⟩
  subst hx2
  exact ⟨y2, h2', e2⟩

/-- **Abscissae of order `2^(n+1)` belong to points of order `2^(n+1)`**: the converse of
`ord_of_addOrderOf`. -/
theorem addOrderOf_of_ord (h2 : (2 : F) ≠ 0) {A : F} :
    ∀ (n : ℕ) {x y : F} (h : (Mont A).toAffine.Nonsingular x y), Ord A (n + 1) x →
      addOrderOf (Point.some x y h) = 2 ^ (n + 1) ∧
        ∀ y' h', (2 ^ n) • Point.some x y h ≠ Point.some 0 y' h'
  | 0, x, y, h, ⟨hx, hq⟩ => by
    have eq := (W_equation _ _ _ _).mp h.1
    have hy : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [eq]; linear_combination x * hq)
    subst hy
    refine ⟨?_, fun y' h' he => ?_⟩
    · have h0 : (2 : ℕ) • Point.some x 0 h = 0 := by
        rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by simp [Affine.negY])
      rw [zero_add, pow_one]
      exact addOrderOf_eq_prime h0 (by simp)
    · rw [pow_zero, one_smul, Point.some.injEq] at he
      exact hx he.1
  | n + 1, x, y, h, ⟨hq, hd⟩ => by
    have eq := (W_equation _ _ _ _).mp h.1
    have hy : y ≠ 0 := by
      rintro rfl
      exact hq (by linear_combination -eq)
    obtain ⟨y2, h2', e2⟩ := two_nsmul_some h2 h hy
    obtain ⟨ho, hne⟩ := addOrderOf_of_ord h2 n h2' hd
    rw [← e2] at ho hne
    have hsplit : ∀ k : ℕ, (2 ^ (k + 1)) • Point.some x y h =
        (2 ^ k) • (2 : ℕ) • Point.some x y h := fun k => by rw [← mul_smul, ← pow_succ]
    refine ⟨addOrderOf_eq_prime_pow ?_ ?_, fun y' h' => ?_⟩
    · rw [hsplit]
      intro h0
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [ho] at hdvd
      have := Nat.le_of_dvd (by positivity) hdvd
      have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    · rw [hsplit, ← ho]
      exact addOrderOf_nsmul_eq_zero _
    · rw [hsplit]
      exact hne y' h'

/-- `Ord` is the order of a point: `x(P)` has order `2^(n+1)` in the sense of `Ord` iff `P` has
exact order `2^(n+1)` in Mathlib's group and `[2ⁿ]P` is not `(0, 0)`. -/
theorem ord_iff (h2 : (2 : F) ≠ 0) {A x y : F} (h : (Mont A).toAffine.Nonsingular x y) (n : ℕ) :
    Ord A (n + 1) x ↔ addOrderOf (Point.some x y h) = 2 ^ (n + 1) ∧
      ∀ y' h', (2 ^ n) • Point.some x y h ≠ Point.some 0 y' h' := by
  refine ⟨addOrderOf_of_ord h2 n h, fun ⟨ho, hne⟩ => ?_⟩
  obtain ⟨x', y', h', e, hord⟩ := ord_of_addOrderOf h2 n _ ho hne
  rw [Point.some.injEq] at e
  rw [e.1]; exact hord

/-- A point whose abscissa has order 4 doubles to a point `(α, 0)` with `α ≠ 0`: the hypothesis
of `rel_of_order_four` and of `Refine.XOnly.fourIsogeny_correct`. -/
theorem Ord.two_nsmul_eq (h2 : (2 : F) ≠ 0) {A t y4 : F} (ht : Ord A 2 t)
    (hK : (Mont A).toAffine.Nonsingular t y4) :
    ∃ α hα, α ≠ 0 ∧ (2 : ℕ) • Point.some t y4 hK = Point.some α 0 hα := by
  have eq := (W_equation _ _ _ _).mp hK.1
  have hy : y4 ≠ 0 := by
    rintro rfl
    exact ht.1 (by linear_combination -eq)
  obtain ⟨y2, h2', e2⟩ := two_nsmul_some h2 hK hy
  have hα : Ord A 1 (dbl A t) := ht.2
  have eq2 := (W_equation _ _ _ _).mp h2'.1
  have hy2 : y2 = 0 :=
    pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [eq2]; linear_combination dbl A t * hα.2)
  subst hy2
  exact ⟨_, h2', hα.1, e2⟩

end Point

end Isogeny4
end MikeVerification.Math
