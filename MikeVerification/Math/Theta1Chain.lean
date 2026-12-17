import MikeVerification.Math.Theta1
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# The theta isogeny chain in dimension 1, on points: its kernel is `⟨[4]T⟩`

`chain N θ e` is the isogeny chain of `Impl.Theta.isogenyChain` in dimension 1: the same
balanced strategy ([Dar25b, Alg. 6.8]; `fill` mirrors `Impl.Theta.fill1`), with the dimension-1
formulas of `Math.Theta1`. At each step the kernel point `K` it consumes determines the
codomain: its dual null point is `H(K⊙²)` and its null point `H(H(K⊙²))`, and the remaining
points are pushed through `Theta1.eval`. Nothing is normalised and nothing is checked.

`chain_hom` (**the chain on points**): if `θ` represents a point `T` of `E_{a,b}` with
`[2^e]T = (a/b, y)`, then

* every step is a theta 2-isogeny (`Theta1.iso`, a group homomorphism) and the codomain null
  point `chain (a, b) θ e` is nondegenerate;
* their composite `Φ : E_{a,b}(F) →+ E'(F)` onto the curve of that null point has kernel
  exactly `⟨[4]T⟩`, a cyclic group of order `2^e` (`[2^(e+1)]T = (α, 0)`,
  `two_pow_nsmul_eq_kerPt`).

The hypothesis on `T` is the one Algorithm 4 needs: `T` is a `2^(e+2)`-torsion point above
the kernel, with `[2^e]T` of theta coordinates `(x : 0)` (half of the points above `(α, 0)`;
`Theta1.kernel_cond_iff`). The proof follows the strategy: every list entry `(θ', o)` at the
step with `n` steps to go represents `Φᵢ([2^(n-o)]T)`, and the orders form an increasing list
in `[1, n]` that contains `n`, so `fill` stops at an entry of order `1` (`fill_spec`).
-/

namespace MikeVerification.Math
namespace Theta1
namespace Chain

variable {F : Type*} [Field F]

/-! ### The chain -/

/-- `n` theta doublings with null point `N`. -/
def dblIter (N : F × F) : ℕ → F × F → F × F
  | 0, θ => θ
  | n + 1, θ => dblIter N n (double N θ)

/-- `Impl.Theta.fill1` in dimension 1: double the first point until its order is `1`. -/
def fill (N : F × F) : ℕ → List ((F × F) × ℕ) → List ((F × F) × ℕ)
  | 0, s => s
  | fuel + 1, s =>
    match s with
    | [] => []
    | (K, o) :: rest =>
      if o = 1 then s
      else
        let m := o / 2
        fill N fuel ((dblIter N m K, o - m) :: (K, o) :: rest)

/-- One step: the codomain has dual null point `H(K⊙²)` for the consumed point `K`. -/
def step (e : ℕ) (st : (F × F) × List ((F × F) × ℕ)) : (F × F) × List ((F × F) × ℕ) :=
  match fill st.1 (e + 2) st.2 with
  | [] => (st.1, [])
  | (K, _) :: rest => (had (had (sq K)), rest.map fun x => (eval (inv (had (sq K))) x.1, x.2 - 1))

/-- The null point of the codomain of the `2^e`-isogeny chain from `N` with kernel point `θ`. -/
def chain (N θ : F × F) (e : ℕ) : F × F :=
  ((List.range e).foldl (fun st _ => step e st) (N, [(θ, e)])).1

theorem foldl_const {α β : Type*} (f : α → α) :
    ∀ (l : List β) (s : α), l.foldl (fun st _ => f st) s = f^[l.length] s
  | [], _ => rfl
  | _ :: l, s => by
    rw [List.foldl_cons, foldl_const f l, List.length_cons, Function.iterate_succ_apply]

/-! ### The strategy -/

/-- The orders in the list are increasing, lie in `[1, n]`, and include `n` when `n > 0`. -/
def Ords (n : ℕ) (l : List ((F × F) × ℕ)) : Prop :=
  l.Pairwise (fun x y => x.2 < y.2) ∧ (∀ x ∈ l, 1 ≤ x.2 ∧ x.2 ≤ n) ∧ (0 < n → ∃ x ∈ l, x.2 = n)

variable [DecidableEq F]

theorem dblIter_rep {N : F × F} (hN : Null N.1 N.2) :
    ∀ (m : ℕ) {P : (Mont (montA N.1 N.2)).toAffine.Point} {θ : F × F},
      ThetaRep N.1 N.2 P θ → ThetaRep N.1 N.2 ((2 ^ m : ℕ) • P) (dblIter N m θ)
  | 0, P, θ, h => by simpa [dblIter] using h
  | m + 1, P, θ, h => by
    have := dblIter_rep hN m (double_rep hN h)
    rw [pow_succ, mul_smul]
    exact this

section Strategy
variable {a b : F} (T : (Mont (montA a b)).toAffine.Point)

/-- Every entry `(θ', o)` of the list represents `Φ([2^(n-o)]T)`. -/
def Pts {N : F × F} (Φ : (Mont (montA a b)).toAffine.Point →+ (Mont (montA N.1 N.2)).toAffine.Point)
    (n : ℕ) (l : List ((F × F) × ℕ)) : Prop :=
  ∀ x ∈ l, ThetaRep N.1 N.2 (Φ ((2 ^ (n - x.2) : ℕ) • T)) x.1

/-- **`fill` stops at an entry of order `1`**, keeping the invariants. -/
theorem fill_spec {N : F × F} (hN : Null N.1 N.2)
    (Φ : (Mont (montA a b)).toAffine.Point →+ (Mont (montA N.1 N.2)).toAffine.Point) {n : ℕ} :
    ∀ (fuel : ℕ) (l : List ((F × F) × ℕ)), Pts T Φ n l → Ords n l →
      (∀ x ∈ l.head?, x.2 ≤ fuel + 1) →
      Pts T Φ n (fill N fuel l) ∧ Ords n (fill N fuel l) ∧ ∀ x ∈ (fill N fuel l).head?, x.2 = 1
  | 0, l, hp, ho, hh => by
    refine ⟨hp, ho, fun x hx => ?_⟩
    have := ho.2.1 x (List.mem_of_mem_head? hx)
    have := hh x hx
    omega
  | fuel + 1, [], hp, ho, _ => ⟨hp, ho, by simp [fill]⟩
  | fuel + 1, (K, o) :: rest, hp, ho, hh => by
    simp only [fill]
    split_ifs with h1
    · exact ⟨hp, ho, by simp [h1]⟩
    · have hK := hp _ List.mem_cons_self
      have hb := ho.2.1 _ List.mem_cons_self
      simp only at hK hb hh
      have ho' : o ≤ fuel + 2 := hh _ rfl
      refine fill_spec hN Φ fuel _ ?_ ?_ ?_
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · have := dblIter_rep hN (o / 2) hK
          rw [← map_nsmul, ← mul_smul, ← pow_add] at this
          simp only
          rwa [show n - (o - o / 2) = o / 2 + (n - o) by omega]
        · exact hp x hx
      · refine ⟨List.Pairwise.cons (fun y hy => ?_) ho.1, fun x hx => ?_, fun hn => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · simp only; omega
          · have := List.rel_of_pairwise_cons ho.1 hy
            simp only at this ⊢; omega
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp only; omega
          · exact ho.2.1 x hx
        · obtain ⟨x, hx, hxn⟩ := ho.2.2 hn
          exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
      · intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        simp only
        omega

/-- The invariant of the chain with `n` steps to go: a nondegenerate null point `N`, the
composite `Φ` of the steps so far, with kernel `⟨[2^(n+2)]T⟩`, sending `[2ⁿ]T` to a point
with theta coordinates `(x : 0)`, and the list of points of the strategy. -/
def Good (n : ℕ) (st : (F × F) × List ((F × F) × ℕ)) : Prop :=
  Null st.1.1 st.1.2 ∧
    ∃ Φ : (Mont (montA a b)).toAffine.Point →+ (Mont (montA st.1.1 st.1.2)).toAffine.Point,
      Φ.ker = AddSubgroup.zmultiples ((2 ^ (n + 2) : ℕ) • T) ∧
      (0 < n → ∃ y h', Φ ((2 ^ n : ℕ) • T) = .some (st.1.1 / st.1.2) y h') ∧
      Pts T Φ n st.2 ∧ Ords n st.2

/-- **One step of the chain is a theta 2-isogeny**, and it keeps the invariant. -/
theorem step_spec {e n : ℕ} (hn : n + 1 ≤ e) {st : (F × F) × List ((F × F) × ℕ)}
    (hG : Good T (n + 1) st) : Good T n (step e st) := by
  obtain ⟨hN, Φ, hker, hcond, hp, ho⟩ := hG
  obtain ⟨hp', ho', hh'⟩ := fill_spec T hN Φ (e + 2) st.2 hp ho (fun x hx => by
    have := ho.2.1 x (List.mem_of_mem_head? hx); omega)
  unfold step
  revert hp' ho' hh'
  generalize fill st.1 (e + 2) st.2 = fl
  intro hp' ho' hh'
  rcases fl with _ | ⟨⟨K, o⟩, rest⟩
  · obtain ⟨x, hx, -⟩ := ho'.2.2 (by omega)
    simp at hx
  have ho1 : o = 1 := hh' _ rfl
  subst ho1
  dsimp only
  have hK := hp' _ List.mem_cons_self
  simp only [Nat.add_sub_cancel] at hK
  obtain ⟨y, h', e2⟩ := hcond (by omega)
  have h2 : (2 : ℕ) • Φ ((2 ^ n : ℕ) • T) = .some (st.1.1 / st.1.2) y h' := by
    rw [← map_nsmul, ← mul_smul, ← pow_succ']; exact e2
  have hd := isoData_of_two_nsmul hN hK h2
  have hk : (eval (inv ((had (sq K)).1, (had (sq K)).2)) K).2 = 0 := eval_self_snd hd.r0 hd.s0
  obtain ⟨h4, -⟩ := kernel_cond hd hK hk
  refine ⟨hd.cod, (iso hd).comp Φ, ?_, ?_, ?_, ?_⟩
  · -- the kernel: `Φ⁻¹⟨[4]Φ([2ⁿ]T)⟩ = ⟨[2^(n+2)]T⟩ + ker Φ = ⟨[2^(n+2)]T⟩`
    have h4' : kerPt hd.null = Φ ((2 ^ (n + 2) : ℕ) • T) := by
      rw [← h4, ← map_nsmul, ← mul_smul, show 4 * 2 ^ n = 2 ^ (n + 2) by ring]
    erw [← AddMonoidHom.comap_ker, ker_iso, h4', ← AddMonoidHom.map_zmultiples,
      AddSubgroup.comap_map_eq, hker, sup_eq_left, AddSubgroup.zmultiples_le,
      show 2 ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) by ring, mul_smul]
    exact AddSubgroup.nsmul_mem_zmultiples _ _
  · intro _
    exact (snd_eq_zero_iff hd.cod (iso_rep hd hK)).mp hk
  · intro x hx
    obtain ⟨⟨A, o⟩, hx0, rfl⟩ := List.mem_map.mp hx
    have hA := hp' _ (List.mem_cons_of_mem _ hx0)
    have := ho'.2.1 _ (List.mem_cons_of_mem _ hx0)
    simp only at hA this ⊢
    rw [show n - (o - 1) = n + 1 - o by omega]
    exact iso_rep hd hA
  · obtain ⟨hpw, hb, hex⟩ := ho'
    rw [List.pairwise_cons] at hpw
    refine ⟨?_, fun x hx => ?_, fun hn0 => ?_⟩
    · rw [List.pairwise_map]
      refine hpw.2.imp_of_mem fun {x y} hx _ hxy => ?_
      have := hpw.1 x hx
      simp only at this hxy ⊢; omega
    · obtain ⟨⟨A, o⟩, hx0, rfl⟩ := List.mem_map.mp hx
      have := hb _ (List.mem_cons_of_mem _ hx0)
      have := hpw.1 _ hx0
      simp only at this ⊢; omega
    · obtain ⟨x, hx, hxn⟩ := hex (by omega)
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only at hxn; omega
      · exact ⟨_, List.mem_map_of_mem hx, by simp only; omega⟩

/-- **Every step is nondegenerate**: the point consumed by the next step has a dual null point
`H(K⊙²)` with nonzero coordinates, and the next null point `H(H(K⊙²))` is nondegenerate. -/
theorem good_head {e n : ℕ} (hn : n + 1 ≤ e) {st : (F × F) × List ((F × F) × ℕ)}
    (hG : Good T (n + 1) st) :
    ∃ K rest, fill st.1 (e + 2) st.2 = (K, 1) :: rest ∧ (had (sq K)).1 ≠ 0 ∧
      (had (sq K)).2 ≠ 0 ∧ Null (had (had (sq K))).1 (had (had (sq K))).2 := by
  obtain ⟨hN, Φ, -, hcond, hp, ho⟩ := hG
  obtain ⟨hp', ho', hh'⟩ := fill_spec T hN Φ (e + 2) st.2 hp ho (fun x hx => by
    have := ho.2.1 x (List.mem_of_mem_head? hx); omega)
  revert hp' ho' hh'
  generalize fill st.1 (e + 2) st.2 = fl
  intro hp' ho' hh'
  rcases fl with _ | ⟨⟨K, o⟩, rest⟩
  · obtain ⟨x, hx, -⟩ := ho'.2.2 (by omega)
    simp at hx
  have ho1 : o = 1 := hh' _ rfl
  subst ho1
  have hK := hp' _ List.mem_cons_self
  simp only [Nat.add_sub_cancel] at hK
  obtain ⟨y, h', e2⟩ := hcond (by omega)
  have h2 : (2 : ℕ) • Φ ((2 ^ n : ℕ) • T) = .some (st.1.1 / st.1.2) y h' := by
    rw [← map_nsmul, ← mul_smul, ← pow_succ']; exact e2
  have hd := isoData_of_two_nsmul hN hK h2
  exact ⟨K, rest, rfl, hd.r0, hd.s0, hd.cod⟩

/-- `[2^(e+1)]T` is the kernel generator `(α, 0)`, so `T` has order `2^(e+2)`. -/
theorem two_pow_nsmul_eq_kerPt (hn : Null a b) {θ : F × F} (h : ThetaRep a b T θ) {e : ℕ}
    (hT : ∃ y h', (2 ^ e : ℕ) • T = .some (a / b) y h') :
    (2 ^ (e + 1) : ℕ) • T = kerPt hn := by
  have hθ := dblIter_rep (N := (a, b)) hn e h
  have h0 := (snd_eq_zero_iff hn hθ).mpr hT
  rw [pow_succ', mul_smul]
  exact two_nsmul_of_snd hn hθ h0

theorem good_init (hn : Null a b) {θ : F × F} (h : ThetaRep a b T θ) {e : ℕ} (he : 0 < e)
    (hT : ∃ y h', (2 ^ e : ℕ) • T = .some (a / b) y h') : Good T e ((a, b), [(θ, e)]) := by
  refine ⟨hn, AddMonoidHom.id _, ?_, fun _ => hT, ?_, ?_⟩
  · have h0 : (2 ^ (e + 2) : ℕ) • T = 0 := by
      rw [pow_succ', mul_smul, two_pow_nsmul_eq_kerPt T hn h hT, two_nsmul_kerPt]
    rw [h0, AddSubgroup.zmultiples_zero_eq_bot]
    ext P
    exact Iff.rfl
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    simpa using h
  · refine ⟨List.pairwise_singleton _ _, fun x hx => ?_, fun _ => ⟨_, List.mem_singleton_self _, rfl⟩⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨he, le_rfl⟩

theorem good_iterate {e : ℕ} {st : (F × F) × List ((F × F) × ℕ)} (hG : Good T e st) :
    ∀ k ≤ e, Good T (e - k) ((step e)^[k] st)
  | 0, _ => hG
  | k + 1, hk => by
    rw [Function.iterate_succ_apply']
    exact step_spec T (n := e - (k + 1)) (by omega)
      (by rw [show e - (k + 1) + 1 = e - k by omega]; exact good_iterate hG k (by omega))

end Strategy

/-- **The dimension-1 theta isogeny chain is a group homomorphism with kernel `⟨[4]T⟩`.** Let
`θ` represent a point `T` of `E_{a,b}` with `[2^e]T = (a/b, y)`. Then the codomain null point
`chain (a, b) θ e` is nondegenerate, and there is a group homomorphism
`Φ : E_{a,b}(F) →+ E'(F)` onto its curve with kernel exactly `⟨[4]T⟩`: the composite of the
`e` theta 2-isogenies `Theta1.iso` of the steps. -/
theorem chain_hom {a b : F} (hn : Null a b) {T : (Mont (montA a b)).toAffine.Point} {θ : F × F}
    (h : ThetaRep a b T θ) {e : ℕ} (hT : ∃ y h', (2 ^ e : ℕ) • T = .some (a / b) y h') :
    Null (chain (a, b) θ e).1 (chain (a, b) θ e).2 ∧
      ∃ Φ : (Mont (montA a b)).toAffine.Point →+
          (Mont (montA (chain (a, b) θ e).1 (chain (a, b) θ e).2)).toAffine.Point,
        Φ.ker = AddSubgroup.zmultiples ((4 : ℕ) • T) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · refine ⟨hn, AddMonoidHom.id _, ?_⟩
    have h0 : (4 : ℕ) • T = 0 := by
      rw [show (4 : ℕ) = 2 * 2 ^ (0 + 1) by norm_num, mul_smul,
        two_pow_nsmul_eq_kerPt T hn h hT, two_nsmul_kerPt]
    rw [h0, AddSubgroup.zmultiples_zero_eq_bot]
    ext P
    exact Iff.rfl
  · have hG := good_iterate T (good_init T hn h he hT) e le_rfl
    rw [Nat.sub_self] at hG
    unfold chain
    rw [foldl_const, List.length_range]
    obtain ⟨hN, Φ, hker, -⟩ := hG
    exact ⟨hN, Φ, hker⟩

end Chain
end Theta1
end MikeVerification.Math
