import MikeVerification.Impl.XOnly
import MikeVerification.Refine.Torsion
import MikeVerification.Math.IsogenyChain
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# Refinement: the 4-isogeny chain of KeyGen is well defined

`Impl.XOnly.fourIsogenyChain` computes the `2^e`-isogeny of Algorithm 1 as `e/2` four-isogenies,
following a balanced strategy: a stack holds multiples `[2^j]K` of the kernel generator,
`fill4` doubles the top until it has order 4, and `chainStep` pops that point, uses it as the
kernel of one 4-isogeny and pushes the rest of the stack through.

This file proves that the stack-based chain computes the reference chain `Math.Isogeny4.chain`,
in which every kernel is obtained by repeated doubling (`fourIsogenyChain_spec`). In particular,
every 4-isogeny of the chain is applied to a kernel generator of exact order 4 whose double is
not `(0, 0)`, which is the precondition of the formulas of Costello–Hisil
(`Refine.XOnly.fourIsogeny_correct`), no intermediate point is ever sent to infinity, and the
result is a point of exact order 4 on the codomain.

`publicKey_spec` instantiates this with the kernel generator `K = P₀ + [x]Q₀` of KeyGen, using
`Refine.Torsion.keyGen_kernel_spec`: whenever `setup` succeeds, for every odd `x` (in particular
every valid secret key) and even `e`, `publicKey` is `normalise` applied to a point of order 4
on the elliptic curve `E_{A'}` reached by the reference chain.

Each step is a group homomorphism with kernel `⟨K⟩` (`Refine.XOnly.fourIsogeny_hom_of_ord`).
What is still not proved is that the composite of the chain has kernel `⟨[4]K⟩`, i.e. that
`E_{A'}` is `E_{M,0}/⟨[4]K⟩`: the chain is treated on abscissae, and lifting it to points of
Mathlib's groups is not done. What `normalise` does
to `A'` is the subject of `Refine.Normalise`.
-/

namespace MikeVerification.Refine.IsogenyChain
open Impl Math Math.Isogeny4 Refine.Curve

variable {p : ℕ} [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))]

private theorem h2 : (2 : Fp2 p) ≠ 0 := Torsion.two_ne_zero

private theorem h4 : (4 : Fp2 p) ≠ 0 := by
  rw [show (4 : Fp2 p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

/-- `(X : Z)` represents the affine abscissa `x`. -/
def Rep (R : XOnly.KPt p) (x : Fp2 p) : Prop := R.2 ≠ 0 ∧ R.1 = x * R.2

/-! ### Doubling -/

/-- `xdbl` computes `dbl`, away from the 2-torsion. -/
theorem xdbl_rep {A A24 C24 x : Fp2 p} {R : XOnly.KPt p} (hC : C24 ≠ 0)
    (hA : 4 * A24 = (A + 2) * C24) (hR : Rep R x) (hx : x * (x ^ 2 + A * x + 1) ≠ 0) :
    Rep (XOnly.xdbl R A24 C24) (dbl A x) := by
  obtain ⟨hZ, hX⟩ := hR
  have hZ' : (XOnly.xdbl R A24 C24).2 = C24 * R.2 ^ 4 * (4 * (x * (x ^ 2 + A * x + 1))) := by
    simp only [XOnly.xdbl]; rw [hX]
    linear_combination (4 * x ^ 2 * R.2 ^ 4) * hA
  have hX' : (XOnly.xdbl R A24 C24).1 = C24 * R.2 ^ 4 * (x ^ 2 - 1) ^ 2 := by
    simp only [XOnly.xdbl]; rw [hX]; ring
  refine ⟨?_, ?_⟩
  · rw [hZ']; exact mul_ne_zero (mul_ne_zero hC (pow_ne_zero _ hZ)) (mul_ne_zero h4 hx)
  · rw [hX', hZ', dbl, mul_left_comm, div_mul_cancel₀ _ (mul_ne_zero h4 hx)]

/-- `xdblIter m` computes `dbl^[m]` on abscissae of order at least `2^(m+1)`. -/
theorem xdblIter_rep {A A24 C24 : Fp2 p} (hC : C24 ≠ 0) (hA : 4 * A24 = (A + 2) * C24) :
    ∀ (m : ℕ) {n : ℕ} {R : XOnly.KPt p} {x : Fp2 p}, 1 ≤ n → Rep R x → Ord A (n + m) x →
      Rep (XOnly.xdblIter A24 C24 m R) ((dbl A)^[m] x)
  | 0, _, _, _, _, hR, _ => hR
  | m + 1, n, R, x, hn, hR, hx => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hx' : Ord A (k + m + 2) x := by
      rw [show k + m + 2 = 1 + k + (m + 1) by omega]; exact hx
    rw [XOnly.xdblIter, Function.iterate_succ_apply]
    refine xdblIter_rep hC hA m hn (xdbl_rep hC hA hR hx'.1) ?_
    rw [show 1 + k + m = k + m + 1 by omega]; exact hx'.2

/-! ### The stack invariant -/

/-- Invariant of the strategy stack `s` (top first) on the curve `E_A`, for a ghost abscissa `x`
of order `2ⁿ`: every entry `(R, o)` represents `[2^(n-o)]x`, of even order `2^o` with `o ≥ 2`;
the orders increase strictly from top to bottom; the bottom entry represents `x` itself. -/
structure Inv (A x : Fp2 p) (n : ℕ) (s : List (XOnly.KPt p × ℕ)) : Prop where
  ord : Ord A n x
  entry : ∀ a ∈ s, 2 ≤ a.2 ∧ a.2 % 2 = 0 ∧ a.2 ≤ n ∧ Rep a.1 ((dbl A)^[n - a.2] x)
  sorted : s.Pairwise (fun a b => a.2 < b.2)
  bottom : ∃ R, (R, n) ∈ s

/-- `fill4` preserves the invariant and stops with a point of order 4 on top. -/
theorem fill4_inv {A A24 C24 x : Fp2 p} {n : ℕ} (hC : C24 ≠ 0) (hA : 4 * A24 = (A + 2) * C24) :
    ∀ (fuel : ℕ) (R : XOnly.KPt p) (o : ℕ) (rest : List (XOnly.KPt p × ℕ)),
      Inv A x n ((R, o) :: rest) → o ≤ 2 * fuel →
      ∃ K rest', XOnly.fill4 A24 C24 fuel ((R, o) :: rest) = (K, 2) :: rest' ∧
        Inv A x n ((K, 2) :: rest')
  | 0, R, o, rest, h, hf => by
    have := (h.entry (R, o) List.mem_cons_self).1
    simp only at this; omega
  | fuel + 1, R, o, rest, h, hf => by
    obtain ⟨ho2, hoe, hon, hR⟩ := h.entry (R, o) List.mem_cons_self
    simp only at ho2 hoe hon hR
    have hstep : XOnly.fill4 A24 C24 (fuel + 1) ((R, o) :: rest) =
        if o = 2 then (R, o) :: rest else
          XOnly.fill4 A24 C24 fuel
            ((XOnly.xdblIter A24 C24 (2 * (o / 4) + o % 2) R, o - (2 * (o / 4) + o % 2)) ::
              (R, o) :: rest) := rfl
    rw [hstep]
    split_ifs with ho
    · subst ho; exact ⟨R, rest, rfl, h⟩
    · set m := 2 * (o / 4) + o % 2 with hm
      have hm1 : 2 ≤ m := by omega
      have hm2 : m + 2 ≤ o := by omega
      have hmo : (o - m) % 2 = 0 := by omega
      refine fill4_inv hC hA fuel _ _ _ ⟨h.ord, ?_, ?_, ?_⟩ (by omega)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · refine ⟨by simp only; omega, hmo, by simp only; omega, ?_⟩
          simp only
          rw [show n - (o - m) = m + (n - o) by omega, Function.iterate_add_apply]
          refine xdblIter_rep hC hA m (n := o - m) (by omega) hR ?_
          rw [show o - m + m = o by omega]
          refine Ord.iterate (by omega) (n - o) ?_
          rw [show o + (n - o) = n by omega]; exact h.ord
        · exact h.entry a ha
      · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, h.sorted⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · simp only; omega
        · have := (List.pairwise_cons.mp h.sorted).1 a ha
          simp only at this ⊢; omega
      · obtain ⟨Rb, hRb⟩ := h.bottom
        exact ⟨Rb, List.mem_cons_of_mem _ hRb⟩

/-! ### One step -/

/-- Invariant of the state of the chain: curve constants `(A24 : C24) = (A + 2 : 4)` and a stack
satisfying `Inv`. -/
structure StInv (e : ℕ) (A x : Fp2 p) (n : ℕ)
    (st : (Fp2 p × Fp2 p) × List (XOnly.KPt p × ℕ)) : Prop where
  hC : st.1.2 ≠ 0
  hA : 4 * st.1.1 = (A + 2) * st.1.2
  inv : Inv A x n st.2
  le : n ≤ e + 2

/-- **`chainStep` is one step of the reference chain.** -/
theorem chainStep_inv {e n : ℕ} {A x : Fp2 p} {st : (Fp2 p × Fp2 p) × List (XOnly.KPt p × ℕ)}
    (h : StInv e A x (n + 4) st) :
    StInv e (step (n + 2) (A, x)).1 (step (n + 2) (A, x)).2 (n + 2) (XOnly.chainStep e st) := by
  obtain ⟨⟨A24, C24⟩, s⟩ := st
  obtain ⟨hC, hA, hinv, hle⟩ := h
  simp only at hC hA hinv
  rcases s with _ | ⟨⟨R, o⟩, rest⟩
  · obtain ⟨_, h0⟩ := hinv.bottom; simp at h0
  have ho := (hinv.entry (R, o) List.mem_cons_self).2.2.1
  simp only at ho
  obtain ⟨K, rest', hfill, hinv'⟩ := fill4_inv hC hA (e + 4) R o rest hinv (by omega)
  have hcs : XOnly.chainStep e ((A24, C24), (R, o) :: rest) =
      ((Isogeny4.codomain K.1 K.2).1, rest'.map fun a =>
        (Isogeny4.eval (Isogeny4.codomain K.1 K.2).2 a.1.1 a.1.2, a.2 - 2)) := by
    simp only [XOnly.chainStep, hfill]; rfl
  rw [hcs]
  set t := (dbl A)^[n + 2] x with ht
  have hKr : Rep K t := (hinv'.entry (K, 2) List.mem_cons_self).2.2.2
  have hto : Ord A 2 t :=
    Ord.iterate (by norm_num) (n + 2) (by rw [show 2 + (n + 2) = n + 4 by omega]; exact hinv'.ord)
  obtain ⟨hrel, -, ht0, ht1, ht2⟩ := hto.rel h2
  have hsorted := List.pairwise_cons.mp hinv'.sorted
  refine ⟨?_, ?_, ⟨Ord.step h2 hinv'.ord, ?_, ?_, ?_⟩, by omega⟩
  · rw [Isogeny4.codomain_eq]; exact mul_ne_zero h4 (pow_ne_zero _ hKr.1)
  · rw [Isogeny4.codomain_eq]
    show 4 * (4 * K.1 ^ 4) = (coeff t + 2) * (4 * K.2 ^ 4)
    rw [hKr.2, coeff]; ring
  · -- the remaining points are pushed through the isogeny
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨ha2, hae, han, haR⟩ := hinv'.entry a (List.mem_cons_of_mem _ ha)
    have hlt := hsorted.1 a ha
    simp only at hlt
    have hax : Ord A (a.2 - 3 + (n + 4 - a.2) + 3) x := by
      rw [show a.2 - 3 + (n + 4 - a.2) + 3 = n + 4 by omega]; exact hinv'.ord
    have hay : Ord A (a.2 - 3 + 3) ((dbl A)^[n + 4 - a.2] x) := by
      refine Ord.iterate (by omega) _ ?_
      rw [show a.2 - 3 + 3 + (n + 4 - a.2) = n + 4 by omega]; exact hinv'.ord
    refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, ?_⟩
    show Rep _ ((dbl (coeff t))^[n + 2 - (a.2 - 2)] (phi t x))
    rw [show n + 2 - (a.2 - 2) = n + 4 - a.2 by omega, ← phi_iterate h2 hto _ hax]
    exact Isogeny4.eval_eq_phi hKr.1 haR.1 hKr.2 haR.2 h2 (num_den_ne_zero h2 hto hay).2
  · refine List.pairwise_map.mpr (hsorted.2.imp_of_mem fun {a b} ha hb hab => ?_)
    have := (hinv'.entry a (List.mem_cons_of_mem _ ha)).1
    simp only; omega
  · obtain ⟨Rb, hRb⟩ := hinv'.bottom
    rcases List.mem_cons.mp hRb with hRb | hRb
    · have := congrArg Prod.snd hRb
      simp only at this; omega
    · exact ⟨_, List.mem_map.mpr ⟨(Rb, n + 4), hRb, rfl⟩⟩

/-! ### The chain -/

theorem foldl_range_eq_iterate {α : Type*} (f : α → α) (k : ℕ) (a : α) :
    (List.range k).foldl (fun st _ => f st) a = f^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']; rfl

theorem chainStep_iterate_inv {e : ℕ} :
    ∀ (k : ℕ) {A x : Fp2 p} {st : (Fp2 p × Fp2 p) × List (XOnly.KPt p × ℕ)},
      StInv e A x (2 * k + 2) st →
      StInv e (chain k (A, x)).1 (chain k (A, x)).2 2 ((XOnly.chainStep e)^[k] st)
  | 0, _, _, _, h => h
  | k + 1, A, x, st, h => by
    rw [Function.iterate_succ_apply]
    have h' : StInv e A x (2 * k + 4) st := h
    exact chainStep_iterate_inv k (chainStep_inv h')

/-- **The strategy-based chain computes the reference chain.** Let `K` represent an abscissa `x`
of order `2^(2k+2)` on `E_A` (whose multiple of order 2 is not `(0, 0)`). Then
`fourIsogenyChain A K (2k)` represents the image of `x` under the reference chain
`Math.Isogeny4.chain` of `k` four-isogenies, an abscissa of order 4 on the codomain. Every
intermediate kernel has exact order 4 and is not above `(0, 0)` (`Math.Isogeny4.Ord.chain`). -/
theorem fourIsogenyChain_spec {A x : Fp2 p} {K : XOnly.KPt p} {k : ℕ} (hK : Rep K x)
    (hx : Ord A (2 * k + 2) x) :
    Rep (XOnly.fourIsogenyChain A K (2 * k)) (chain k (A, x)).2 ∧
      Ord (chain k (A, x)).1 2 (chain k (A, x)).2 := by
  have h0 : StInv (2 * k) A x (2 * k + 2) (((A + 2) / 4, 1), [(K, 2 * k + 2)]) := by
    refine ⟨one_ne_zero, ?_, ⟨hx, ?_, List.pairwise_singleton _ _, K, List.mem_singleton.mpr rfl⟩,
      le_rfl⟩
    · show 4 * ((A + 2) / 4) = (A + 2) * 1
      rw [mul_div_cancel₀ _ h4, mul_one]
    · intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨by simp only; omega, by simp only; omega, le_rfl, by simpa using hK⟩
  have h := chainStep_iterate_inv k h0
  refine ⟨?_, h.inv.ord⟩
  have hinv := h.inv
  obtain ⟨R, hR⟩ := hinv.bottom
  have hs : ((XOnly.chainStep (2 * k))^[k] (((A + 2) / 4, 1), [(K, 2 * k + 2)])).2 = [(R, 2)] := by
    generalize ((XOnly.chainStep (2 * k))^[k] (((A + 2) / 4, 1), [(K, 2 * k + 2)])).2 = s
      at hinv hR
    have hall : ∀ a ∈ s, a.2 = 2 := fun a ha => by
      have := hinv.entry a ha; omega
    rcases s with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hR
    · rw [List.mem_singleton.mp hR]
    · have := (List.pairwise_cons.mp hinv.sorted).1 b List.mem_cons_self
      have ha := hall a List.mem_cons_self
      have hb := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
      omega
  have hres : XOnly.fourIsogenyChain A K (2 * k) = R := by
    simp only [XOnly.fourIsogenyChain, Nat.mul_div_cancel_left k (by norm_num : 0 < 2),
      foldl_range_eq_iterate, hs]
  rw [hres]
  have := (hinv.entry (R, 2) hR).2.2.2
  simpa using this

/-! ### KeyGen -/

section Mike
open Impl.Mike
variable {pr : Prm} [Fact pr.p.Prime] [Fact (¬ IsSquare (-1 : ZMod pr.p))]

/-- What `publicKey_spec` proves about `publicKey pr S x`: the abscissa `x₀` of
`K = P₀ + [x]Q₀` has order `2^(e+2)` on `E_{M,0}`; its image under the reference chain of `e/2`
four-isogenies has order 4 on the codomain `E_{A'}`, an elliptic curve; and `publicKey` is
`normalise` applied to a representative `R` of that image. -/
def KeyGenChain (pr : Prm) [Fact pr.p.Prime] [Fact (¬ IsSquare (-1 : ZMod pr.p))]
    (S : Setup pr.p) (x : ℕ) : Prop :=
  let E := Impl.Curve.montgomery S.A0
  let x₀ := (E.add S.P0 (E.smul x S.Q0)).x
  let c := chain (pr.e / 2) (S.A0, x₀)
  Ord S.A0 (pr.e + 2) x₀ ∧ Ord c.1 2 c.2 ∧ (Mont c.1).IsElliptic ∧
    ∃ R, Rep R c.2 ∧ publicKey pr S x = normalise R

/-- **The 4-isogeny chain of KeyGen is well defined.** Whenever `setup` succeeds, for even
`e ≥ 2` and an odd scalar `x`, `publicKey` runs the reference chain on the kernel generator
`K = P₀ + [x]Q₀`: every 4-isogeny has a kernel of exact order 4 not above `(0, 0)`, and the
result is a point of order 4 on an elliptic curve. -/
theorem publicKey_spec {S : Setup pr.p} (h : setup pr = some S) (he : pr.e % 2 = 0)
    (he2 : 2 ≤ pr.e) {x : ℕ} (hx : Odd x) : KeyGenChain pr S x := by
  unfold KeyGenChain
  intro E x₀ c
  obtain ⟨K, hK, ho, hne⟩ := Torsion.keyGen_kernel_spec h x
  obtain ⟨x', y', h', rfl, hord⟩ :=
    ord_of_addOrderOf (A := S.A0) h2 (pr.e + 1) K ho (fun y hy heq => by
      have hy0 : y = 0 := by
        have := (W_equation _ _ _ _).mp hy.1
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [this]; ring)
      subst hy0
      exact hne hx (congrArg (ofPoint (E := Impl.Curve.montgomery S.A0)) heq))
  have hx₀ : x₀ = x' := by
    show (Impl.Curve.add _ S.P0 _).x = x'
    rw [← hK]; rfl
  obtain ⟨k, hk⟩ : ∃ k, pr.e = 2 * k := ⟨pr.e / 2, by omega⟩
  have hk' : pr.e / 2 = k := by omega
  have hord' : Ord S.A0 (2 * k + 2) x₀ := by rw [hx₀, ← hk]; exact hord
  obtain ⟨hrep, hordc⟩ := fourIsogenyChain_spec (K := (x₀, 1)) ⟨one_ne_zero, (mul_one _).symm⟩ hord'
  have hord₀ : Ord S.A0 (pr.e + 2) x₀ := by rw [hk]; exact hord'
  refine ⟨hord₀, ?_, ?_, XOnly.fourIsogenyChain S.A0 (x₀, 1) (2 * k), ?_, ?_⟩
  · show Ord (chain (pr.e / 2) (S.A0, x₀)).1 2 (chain (pr.e / 2) (S.A0, x₀)).2
    rw [hk']; exact hordc
  · show (Mont (chain (pr.e / 2) (S.A0, x₀)).1).IsElliptic
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hk']
    exact chain_isElliptic h2 j (by rw [show 2 * j + 4 = 2 * (j + 1) + 2 by omega]; exact hord')
  · show Rep _ (chain (pr.e / 2) (S.A0, x₀)).2
    rw [hk']; exact hrep
  · show publicKey pr S x = normalise (XOnly.fourIsogenyChain S.A0 (x₀, 1) (2 * k))
    rw [← hk]; rfl

end Mike

end MikeVerification.Refine.IsogenyChain
