import MikeVerification.Math.Invariants

/-!
# Changes of `[i]`-adapted theta structure and Proposition H.2

The proof of Theorem 4.2 in Appendix H.2 reduces, via Lemmas H.2–H.3 and the theta
transformation formula, to the following situation. Two `𝔽_p`-rational `[i]`-adapted theta
structures on isomorphic fourfolds have theta null points `b, b'` (in the adapted coordinates
of Corollary G.3, so with zeros at the `[i]`-odd indices `5, 7, 10, 11, 13, 14`) related by

  `b' ∘ π = λ · ε · b`

where `π : Z₂⁴ → Z₂⁴` is the index permutation induced by a matrix `U ∈ GL₄(𝔽₂)`
(from the block `diag(U, U⁻ᵀ)` of a symplectic change of basis), `ε` is a choice of signs `±1`
(from the block `(1 B; 0 1)`, Proposition H.1), and `λ` a scalar.

This file proves the combinatorial content:

* `propH2`: **Proposition H.2.** Every `U ∈ GL₄(𝔽₂)` whose index permutation preserves the set
  of `[i]`-odd indices induces, on the ten `[i]`-even indices in the labelling of Lemma H.1, a
  permutation lying in `S_MIKE`. (Proved by exhaustive kernel computation over the `16⁴`
  candidate matrices; the paper does this in SageMath.)
* `smikeList`: the 72 elements of `S_MIKE`, with `smikeList_subset`.
* `thm42_of_thetaChange`: given the relation `b' ∘ π = λ ε b` for `[i]`-symmetric null points
  with nonvanishing `[i]`-even adapted coordinates, the MIKE invariants satisfy
  `I_MIKE(a') = λ⁻² · σ(I_MIKE(a))` for some `σ ∈ S_MIKE` — the conclusion of Theorem 4.2.
* `imike_of_thetaChange`: what the hashed invariants need, under weaker hypotheses: for *any*
  injective `π` fixing `0`, and with no nonvanishing condition, `I₀` and the power sums
  `J_n` rescale by `λ²` and `λ^{2n}`. This is what `Refine.Protocol.mike_correct` uses.
-/

namespace MikeVerification.Math.Invariants

/-! ### `Z₂⁴` as `Fin 16` and `GL₄(𝔽₂)` as index permutations -/

/-- Addition in `Z₂⁴ ≅ Fin 16` (bitwise xor). -/
def xor16 (i j : Fin 16) : Fin 16 :=
  ⟨i.val ^^^ j.val, by simpa using Nat.xor_lt_two_pow (n := 4) i.isLt j.isLt⟩

/-- The `𝔽₂`-linear map `Z₂⁴ → Z₂⁴` sending the basis vectors `1, 2, 4, 8` to `u 0, …, u 3`,
i.e. the matrix with columns `u`. -/
def linOf (u : Fin 4 → Fin 16) (i : Fin 16) : Fin 16 :=
  xor16 (xor16 (if i.val &&& 1 = 0 then 0 else u 0) (if i.val &&& 2 = 0 then 0 else u 1))
    (xor16 (if i.val &&& 4 = 0 then 0 else u 2) (if i.val &&& 8 = 0 then 0 else u 3))

/-- The permutations of `Fin 16` induced by `GL₄(𝔽₂)`. -/
def IsLinear (π : Fin 16 → Fin 16) : Prop := ∃ u, π = linOf u

/-! ### The 72 elements of `S_MIKE` -/

/-- Closure of a list of permutations under left multiplication by `g₁, g₂` (with fuel). -/
def closure : ℕ → List (Equiv.Perm (Fin 10)) → List (Equiv.Perm (Fin 10))
  | 0, l => l
  | n + 1, l =>
    let l' := (l ++ l.flatMap fun σ => [g₁ * σ, g₂ * σ]).dedup
    if l'.length = l.length then l else closure n l'

theorem closure_subset {n : ℕ} {l : List (Equiv.Perm (Fin 10))} (hl : ∀ σ ∈ l, σ ∈ SMIKE) :
    ∀ σ ∈ closure n l, σ ∈ SMIKE := by
  induction n generalizing l with
  | zero => exact hl
  | succ n ih =>
    intro σ hσ
    simp only [closure] at hσ
    split_ifs at hσ with h
    · exact hl σ hσ
    · refine ih (fun τ hτ => ?_) σ hσ
      rw [List.mem_dedup, List.mem_append, List.mem_flatMap] at hτ
      rcases hτ with hτ | ⟨ρ, hρ, hτ⟩
      · exact hl τ hτ
      · have hρ' := hl ρ hρ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl
        · exact SMIKE.mul_mem (Subgroup.subset_closure (by simp)) hρ'
        · exact SMIKE.mul_mem (Subgroup.subset_closure (by simp)) hρ'

/-- The elements of `S_MIKE`, as a list. -/
def smikeList : List (Equiv.Perm (Fin 10)) := closure 10 [1]

theorem smikeList_subset : ∀ σ ∈ smikeList, σ ∈ SMIKE :=
  closure_subset fun σ hσ => by
    simp only [List.mem_singleton] at hσ; subst hσ; exact SMIKE.one_mem

/-- `|S_MIKE| = 72` (Remark H.2). -/
theorem smikeList_length : smikeList.length = 72 := by decide +kernel

/-! ### Proposition H.2 -/

/-- The images `σ(0), …, σ(9)` of a permutation. -/
def imgs (σ : Fin 10 → Fin 10) : List (Fin 10) := (List.finRange 10).map σ

/-- The permutation of `[i]`-even indices induced by `π`, in the labelling of Lemma H.1. -/
def induced (π : Fin 16 → Fin 16) (k : Fin 10) : Fin 10 := ilabInv (π (ilab k))

/-- The decidable kernel of Proposition H.2 for one matrix `u`: if `linOf u` is injective and
preserves the `[i]`-odd indices, then it maps `[i]`-even indices to `[i]`-even indices and the
induced permutation is one of the 72. -/
def check (u : Fin 4 → Fin 16) : Bool :=
  !(oddList.all (fun j => decide (linOf u j ∈ oddList)) &&
      decide (((List.finRange 16).map (linOf u)).Nodup)) ||
    (decide (imgs (induced (linOf u)) ∈ smikeList.map (fun σ : Equiv.Perm (Fin 10) => imgs σ)) &&
      (List.finRange 10).all fun k => decide (linOf u (ilab k) ∉ oddList))

/-- `check u` holds as soon as `linOf u` sends one `[i]`-odd index outside `oddList`. -/
theorem check_of_not_mem {u : Fin 4 → Fin 16} {j : Fin 16} (hj : j ∈ oddList)
    (h : linOf u j ∉ oddList) : check u = true := by
  have : oddList.all (fun j => decide (linOf u j ∈ oddList)) = false := by
    rw [Bool.eq_false_iff, ne_eq, List.all_eq_true, not_forall]
    exact ⟨j, by simpa using ⟨hj, h⟩⟩
  simp [check, this]

theorem xor16_zero (a : Fin 16) : xor16 a 0 = a := Fin.ext (by simp [xor16])

theorem zero_xor16 (a : Fin 16) : xor16 0 a = a := Fin.ext (by simp [xor16])

theorem linOf_five (a b c d : Fin 16) : linOf ![a, b, c, d] 5 = xor16 a c := by
  simp [linOf, xor16_zero]

theorem linOf_seven (a b c d : Fin 16) : linOf ![a, b, c, d] 7 = xor16 (xor16 a b) c := by
  simp [linOf, xor16_zero]

theorem linOf_ten (a b c d : Fin 16) : linOf ![a, b, c, d] 10 = xor16 b d := by
  simp [linOf, zero_xor16]

theorem linOf_eleven (a b c d : Fin 16) : linOf ![a, b, c, d] 11 = xor16 (xor16 a b) d := by
  simp [linOf, zero_xor16]

theorem linOf_thirteen (a b c d : Fin 16) : linOf ![a, b, c, d] 13 = xor16 a (xor16 c d) := by
  simp [linOf, xor16_zero]

theorem linOf_fourteen (a b c d : Fin 16) : linOf ![a, b, c, d] 14 = xor16 b (xor16 c d) := by
  simp [linOf, zero_xor16]

set_option maxRecDepth 100000 in
/-- The exhaustive computation over all `16⁴` matrices, pruned: each `[i]`-odd index is tested
as soon as the columns it involves are chosen (`check_of_not_mem`), so the full test runs on
the `144` matrices that preserve the `[i]`-odd indices instead of all `65536`. -/
theorem check_all : (List.finRange 16).all fun a => (List.finRange 16).all fun c =>
    !decide (xor16 a c ∈ oddList) || (List.finRange 16).all fun b =>
      !decide (xor16 (xor16 a b) c ∈ oddList) || (List.finRange 16).all fun d =>
        !decide (xor16 b d ∈ oddList) || !decide (xor16 (xor16 a b) d ∈ oddList) ||
          !decide (xor16 a (xor16 c d) ∈ oddList) || !decide (xor16 b (xor16 c d) ∈ oddList) ||
          check ![a, b, c, d] := by
  decide +kernel

theorem check_true (u : Fin 4 → Fin 16) : check u = true := by
  have hu : u = ![u 0, u 1, u 2, u 3] := by
    funext b; fin_cases b <;> rfl
  rw [hu]
  have h := check_all
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h (u 0) (u 2) with h5 | h
  · exact check_of_not_mem (j := 5) (by decide) (by rwa [linOf_five])
  rcases h (u 1) with h7 | h
  · exact check_of_not_mem (j := 7) (by decide) (by rwa [linOf_seven])
  rcases h (u 3) with (((h10 | h11) | h13) | h14) | h
  · exact check_of_not_mem (j := 10) (by decide) (by rwa [linOf_ten])
  · exact check_of_not_mem (j := 11) (by decide) (by rwa [linOf_eleven])
  · exact check_of_not_mem (j := 13) (by decide) (by rwa [linOf_thirteen])
  · exact check_of_not_mem (j := 14) (by decide) (by rwa [linOf_fourteen])
  exact h

theorem imgs_injective : Function.Injective imgs := by
  intro σ τ h
  funext k
  have := congrArg (fun l => l[k.val]?) h
  simpa [imgs, List.getElem?_map] using this

/-- **Proposition H.2.** If `U ∈ GL₄(𝔽₂)` permutes the `[i]`-odd indices, then it permutes the
`[i]`-even indices and the induced permutation (in the labelling of Lemma H.1) is in
`S_MIKE`. -/
theorem propH2 {π : Fin 16 → Fin 16} (hπ : IsLinear π) (hinj : Function.Injective π)
    (hodd : ∀ j ∈ oddList, π j ∈ oddList) :
    (∀ k, π (ilab k) ∉ oddList) ∧ ∃ σ ∈ SMIKE, ∀ k, σ k = induced π k := by
  obtain ⟨u, rfl⟩ := hπ
  have h := check_true u
  have hnd : ((List.finRange 16).map (linOf u)).Nodup :=
    (List.nodup_map_iff_inj_on (List.nodup_finRange 16)).mpr fun x _ y _ hxy => hinj hxy
  have hod : oddList.all (fun j => decide (linOf u j ∈ oddList)) = true := by
    simpa [List.all_eq_true] using hodd
  simp only [check, hod, hnd, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨hmem, heven⟩ := h
  obtain ⟨σ, hσ, hσ'⟩ := List.mem_map.mp hmem
  exact ⟨heven, σ, smikeList_subset σ hσ, fun k => congrFun (imgs_injective hσ') k⟩

/-! ### Theorem 4.2 from the change of theta structure -/

variable {F : Type*} [CommRing F]

/-- **Theorem 4.2 (⇒), coordinate form.** Let `a, a'` be `[i]`-symmetric theta null points whose
`[i]`-adapted coordinates `b = adapted a`, `b' = adapted a'` satisfy `b (π i) = λ ε_i b' i` for a
`GL₄(𝔽₂)`-permutation `π`, signs `ε_i = ±1` and a unit `λ`, with the `[i]`-even coordinates of
`b` nonzero. Then `I_MIKE(a') = λ⁻² · σ(I_MIKE(a))` for some `σ ∈ S_MIKE`. -/
theorem thm42_of_thetaChange {a a' : Fin 16 → F} (ha : Sym a) (ha' : Sym a')
    (hnz : ∀ j ∉ oddList, adapted a j ≠ 0) {π : Fin 16 → Fin 16} (hπ : IsLinear π)
    (hinj : Function.Injective π) {ε : Fin 16 → F} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (l : Fˣ)
    (h : ∀ i, adapted a (π i) = l * ε i * adapted a' i) :
    ∃ σ ∈ SMIKE, IMIKE a' = fun k => ((l⁻¹ : Fˣ) : F) ^ 2 * act σ (IMIKE a) k := by
  have hodd : ∀ j ∈ oddList, π j ∈ oddList := by
    intro j hj
    by_contra hc
    exact hnz _ hc (by rw [h, adapted_odd_eq_zero ha' hj, mul_zero])
  obtain ⟨heven, σ, hσ, hσk⟩ := propH2 hπ hinj hodd
  refine ⟨σ, hσ, ?_⟩
  funext k
  have hε2 : ε (ilab k) ^ 2 = 1 := by rcases hε (ilab k) with h1 | h1 <;> simp [h1]
  rw [IMIKE_eq_adapted_sq ha, IMIKE_eq_adapted_sq ha']
  simp only [act, hσk, induced, ilab_ilabInv (heven k)]
  have := congrArg (· ^ 2) (h (ilab k))
  rw [this, mul_pow, mul_pow, hε2, mul_one, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow,
    one_mul]

/-! ### What the hashed invariants need from a change of theta structure

The correctness of MIKE does not need the full conclusion of Theorem 4.2: the hashed value
(Algorithm 3) depends only on `I₀` and the power sums `J_k` of `I₁, …, I₉`, which are invariant
under *every* permutation of `I₁, …, I₉`, not only those of `S_MIKE`. So the change of theta
structure may be any bijection of `Z₂⁴` fixing `0` (the `GL₄(𝔽₂)` permutations of Lemmas H.2–H.3
are among them, `linOf_zero`), and no coordinate needs to be nonzero: a bijection that sends an
`[i]`-odd index to an `[i]`-even one only meets zero coordinates there, and these do not
contribute to the power sums. -/

/-- A `GL₄(𝔽₂)` index permutation fixes `0`. -/
theorem linOf_zero (u : Fin 4 → Fin 16) : linOf u 0 = 0 := by
  simp [linOf, xor16_zero]

theorem ilab_injective : Function.Injective ilab := by decide

theorem mem_odd_of_notMem_image {j : Fin 16} (h : j ∉ Finset.univ.image ilab) : j ∈ oddList := by
  revert j; decide

/-- A function on `Z₂⁴` vanishing at the `[i]`-odd indices has the same sum over the `[i]`-even
indices (in the labelling of Lemma H.1) as over all of `Z₂⁴`. -/
theorem sum_ilab {M : Type*} [AddCommMonoid M] {f : Fin 16 → M} (hf : ∀ j ∈ oddList, f j = 0) :
    ∑ k, f (ilab k) = ∑ j, f j := by
  rw [← Finset.sum_image (f := f) fun x _ y _ h => ilab_injective h]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j (mem_odd_of_notMem_image hj)

/-- At an `[i]`-symmetric null point, `Σₖ I_k^n = Σⱼ b_j^{2n}` over all sixteen adapted
coordinates, for `n ≥ 1`. -/
theorem sum_IMIKE_pow {a : Fin 16 → F} (ha : Sym a) {n : ℕ} (hn : n ≠ 0) :
    ∑ k, IMIKE a k ^ n = ∑ j, adapted a j ^ (2 * n) := by
  rw [IMIKE_eq_adapted_sq ha]
  simp only [← pow_mul]
  exact sum_ilab (f := fun j => adapted a j ^ (2 * n)) fun j hj => by
    rw [adapted_odd_eq_zero ha hj, zero_pow (by omega)]

/-- **Theorem 4.2 (⇒), the part the hash needs.** Let `a, a'` be `[i]`-symmetric theta null
points whose adapted coordinates satisfy `b (π i) = λ ε_i b' i` for an injective `π` fixing `0`
and signs `ε_i = ±1`. Then `I₀ = λ² I₀'` and `J_n = λ^{2n} J_n'` for every `n ≥ 1`. No
coordinate needs to be nonzero, and `π` need not be linear. -/
theorem imike_of_thetaChange {a a' : Fin 16 → F} (ha : Sym a) (ha' : Sym a')
    {π : Fin 16 → Fin 16} (hπ : Function.Injective π) (h0 : π 0 = 0) {ε : Fin 16 → F}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (l : F) (h : ∀ i, adapted a (π i) = l * ε i * adapted a' i) :
    IMIKE a 0 = l ^ 2 * IMIKE a' 0 ∧
      ∀ n, n ≠ 0 → J (IMIKE a) n = (l ^ 2) ^ n * J (IMIKE a') n := by
  have hsq : ∀ i, adapted a (π i) ^ 2 = l ^ 2 * adapted a' i ^ 2 := fun i => by
    rw [h]; rcases hε i with e | e <;> rw [e] <;> ring
  have hI0 : IMIKE a 0 = l ^ 2 * IMIKE a' 0 := by
    rw [IMIKE_eq_adapted_sq ha, IMIKE_eq_adapted_sq ha']
    have := hsq 0
    rw [h0] at this
    exact this
  refine ⟨hI0, fun n hn => ?_⟩
  rw [J_eq, J_eq, sum_IMIKE_pow ha hn, sum_IMIKE_pow ha' hn, hI0]
  have hb : Function.Bijective π := Finite.injective_iff_bijective.mp hπ
  rw [← Equiv.sum_comp (Equiv.ofBijective π hb) (fun j => adapted a j ^ (2 * n))]
  simp only [Equiv.ofBijective_apply, pow_mul, hsq, mul_pow, ← Finset.mul_sum]
  ring

end MikeVerification.Math.Invariants
