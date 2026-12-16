import MikeVerification.Math.IsogenyChain
import MikeVerification.Math.Isogeny4Hom
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# The 4-isogeny chain of KeyGen on points: its kernel is `⟨[4]K⟩`

`Math.IsogenyChain` follows the chain of KeyGen on abscissae: `chain k (A, x)` applies `k`
four-isogenies to `E_A` and to an abscissa `x` of order `2^(2k+2)`, each kernel being computed by
repeated doubling. `Math.Isogeny4Hom` shows that one step is a group homomorphism with kernel
`⟨K⟩`. This file lifts the chain to points of Mathlib's groups.

* `pow_two_nsmul_some`: `[2ᵐ](x, y)` has abscissa `dblᵐ(x)`, along points whose abscissae have
  large enough order.
* `chain_hom` (**the kernel of the chain**): if `K = (x, y)` lies on `E_A` and `x` has order
  `2^(2k+2)` (`Ord`, i.e. `K` has exact order `2^(2k+2)` and is not above `(0, 0)`), then there
  is a group homomorphism `Ψ : E_A(F) →+ E_{A'}(F)`, `A' = (chain k (A, x)).1`, whose kernel is
  exactly `⟨[4]K⟩` and which sends `K` to a point with abscissa `(chain k (A, x)).2`. The proof
  is an induction on `k`. The kernel of `Ψ' ∘ ψ` is `ψ⁻¹⟨[4]ψK⟩ = ⟨[4]K⟩ + ker ψ`, and
  `ker ψ = ⟨[2^(2k+2)]K⟩` lies in `⟨[4]K⟩`.

The construction needs a square root `i` of `-1` in `F` (it rescales by `t (t² - 1)/(2 i y₄)` at
each step), which `𝔽_{p²}` has.
-/

namespace MikeVerification.Math
namespace Isogeny4

variable {F : Type*} [Field F] [DecidableEq F]

/-- `[2ᵐ](x, y) = (dblᵐ(x), y')`, as long as the abscissa has order at least `2^(m+1)`. -/
theorem pow_two_nsmul_some (h2 : (2 : F) ≠ 0) (n : ℕ) :
    ∀ (m : ℕ) {A x y : F} (h : (Mont A).toAffine.Nonsingular x y), Ord A (n + m + 1) x →
      ∃ y' h', (2 ^ m : ℕ) • Point.some x y h = Point.some ((dbl A)^[m] x) y' h'
  | 0, _, _, y, h, _ => ⟨y, h, by simp⟩
  | m + 1, A, x, y, h, hx => by
    have hx' : Ord A (n + m + 2) x := hx
    have hy : y ≠ 0 := by
      rintro rfl
      have := (W_equation _ _ _ _).mp h.1
      exact hx'.1 (by linear_combination -this)
    obtain ⟨y2, h2', e2⟩ := two_nsmul_some h2 h hy
    obtain ⟨y', h', e⟩ := pow_two_nsmul_some h2 n m h2' hx'.2
    refine ⟨y', h', ?_⟩
    rw [pow_succ, mul_smul, e2, e]
    rfl

/-- **The chain of KeyGen is a group homomorphism with kernel `⟨[4]K⟩`.** Let `K = (x, y)` be a
point of `E_A(F)` whose abscissa has order `2^(2k+2)`, and let `i² = -1`. Then there is a group
homomorphism `Ψ : E_A(F) →+ E_{A'}(F)` onto the codomain `A' = (chain k (A, x)).1` of the
reference chain, with kernel `⟨[4]K⟩`, sending `K` to a point with abscissa
`(chain k (A, x)).2`. -/
theorem chain_hom (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    ∀ (k : ℕ) {A x y : F} (h : (Mont A).toAffine.Nonsingular x y), Ord A (2 * k + 2) x →
      ∃ Ψ : (Mont A).toAffine.Point →+ (Mont (chain k (A, x)).1).toAffine.Point,
        Ψ.ker = AddSubgroup.zmultiples ((4 : ℕ) • Point.some x y h) ∧
        ∃ y' h', Ψ (Point.some x y h) = Point.some (chain k (A, x)).2 y' h'
  | 0, A, x, y, h, hx => by
    refine ⟨AddMonoidHom.id _, ?_, y, h, rfl⟩
    have h4 : (4 : ℕ) • Point.some x y h = 0 := by
      have := ((ord_iff h2 h 1).mp hx).1
      rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num, ← this]
      exact addOrderOf_nsmul_eq_zero _
    rw [h4, AddSubgroup.zmultiples_zero_eq_bot]
    ext P
    exact Iff.rfl
  | k + 1, A, x, y, h, hx => by
    have hx' : Ord A (2 * k + 4) x := hx
    -- the kernel generator of the first step: `[2^(2k+2)]K = (t, y₄)`, of order 4
    obtain ⟨y4, hK, eK⟩ := pow_two_nsmul_some h2 1 (2 * k + 2) h
      (by rw [show 1 + (2 * k + 2) + 1 = 2 * k + 4 by omega]; exact hx')
    have ht : Ord A 2 ((dbl A)^[2 * k + 2] x) := Ord.iterate (by norm_num) (2 * k + 2)
      (by rw [show 2 + (2 * k + 2) = 2 * k + 4 by omega]; exact hx')
    obtain ⟨α, hα, hα0, h2K⟩ := ht.two_nsmul_eq h2 hK
    have hd := Isogeny4Hom.Data.of_two_nsmul hi h2 hα0 h2K
    have hker : (Isogeny4Hom.iso4 hd).ker =
        AddSubgroup.zmultiples ((2 ^ (2 * k + 2) : ℕ) • Point.some x y h) := by
      rw [eK]; exact Isogeny4Hom.ker_iso4 hd hK
    -- the image of `K`, of order `2^(2k+2)` on the codomain
    have hden : den ((dbl A)^[2 * k + 2] x) x ≠ 0 :=
      (num_den_ne_zero h2 ht (m := 2 * k + 1)
        (by rw [show 2 * k + 1 + 3 = 2 * k + 4 by omega]; exact hx')).2
    obtain ⟨Y, hY, eY⟩ := Isogeny4Hom.iso4_some hd h hden
    have hx1 : Ord (step (2 * k + 2) (A, x)).1 (2 * k + 2) (step (2 * k + 2) (A, x)).2 :=
      Ord.step h2 (n := 2 * k) hx'
    obtain ⟨Ψ', hker', y', h', e'⟩ := chain_hom h2 hi k hY hx1
    refine ⟨Ψ'.comp (Isogeny4Hom.iso4 hd), ?_, y', h', ?_⟩
    · have h4 : (4 : ℕ) • Point.some _ Y hY =
          Isogeny4Hom.iso4 hd ((4 : ℕ) • Point.some x y h) := by
        rw [map_nsmul, eY]
      erw [← AddMonoidHom.comap_ker, hker', h4, ← AddMonoidHom.map_zmultiples,
        AddSubgroup.comap_map_eq, hker, sup_eq_left, AddSubgroup.zmultiples_le,
        show 2 ^ (2 * k + 2) = 2 ^ (2 * k) * 4 by ring, mul_smul]
      exact AddSubgroup.nsmul_mem_zmultiples _ _
    · show Ψ' (Isogeny4Hom.iso4 hd (Point.some x y h)) = _
      rw [eY]
      exact e'

end Isogeny4
end MikeVerification.Math
