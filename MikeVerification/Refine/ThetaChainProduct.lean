import MikeVerification.Refine.ThetaProduct
import MikeVerification.Math.Theta1Chain

/-!
# Refinement: the dimension-4 isogeny chain on products of elliptic curves

`Impl.Theta.isogenyChain` runs the balanced strategy of [Dar25b, Alg. 6.8]: it doubles kernel
points (`fill1`), computes a codomain with Algorithm 4 (`isogenyCodomain`), and pushes the
remaining points through the 2-isogeny (`isogenyEval`). `Chain1` is the same strategy on four
dimension-1 theta points at a time, with the dimension-1 formulas of `Math.Theta1`. Its
codomain step reads the dual null points `(rₖ : sₖ)` off the kernel points (`codR`: `H(K₁²)`
in factors 1, 2 and `H(K₂²)` in factors 0, 3), and it fails (`none`) if a step is degenerate
(`stepOK`).

`isogenyChain_prod`: **started on product inputs, `Impl.Theta.isogenyChain` follows `Chain1`.**
If `Chain1.isogenyChain` succeeds with null points `N'`, the theta structure returned by the
implementation is a theta structure of the product of the curves of `N'`: its null point is a
nonzero multiple of `prod4 N'`, and so are its auxiliary points.

`isogenyChain_eq`: **`Chain1` is two dimension-1 chains.** Factor 2 only sees factor 2 of the
first kernel point and factor 3 only factor 3 of the second; factors 1 and 0 copy their null
points. So the null points of `Chain1` are those of the dimension-1 chain `Theta1.Chain.chain`
run from `(N 2, τ.1 2)` and from `(N 3, τ.2 3)`.

`isogenyChain_prod_hom` (**the chain on points**): with `Theta1.Chain.chain_hom`, when the
kernel points represent `T₁ ∈ E₁` and `T₀ ∈ E₀` with `[2^e]Tⱼ = (a/b, y)`, the implementation
returns a theta structure of `E'₀ × E'₁ × E'₁ × E'₀`, where `E'ⱼ` is the codomain of a group
homomorphism `Φⱼ : Eⱼ(F) →+ E'ⱼ(F)` with kernel `⟨[4]Tⱼ⟩`, the composite of the theta
2-isogenies of the steps.

`isogenyChain_diag_hom` (**unconditionally**): for the diagonal kernel points
`(σ, σ)`, `σ = (θ₀, θ₁, θ₁, θ₀)`, `Chain1` never fails, so the success hypothesis goes: the
implementation's chain computes the product of the two dimension-1 chains of 2-isogenies.
-/

namespace MikeVerification.Refine.ThetaProduct
open Impl.Theta Refine.Theta Math

variable {F : Type*} [Field F] [DecidableEq F]

/-- Four dimension-1 theta points, one per factor. -/
abbrev Q4 (F : Type*) := Fin 4 → F × F

namespace Chain1

/-- Doubling on each factor. -/
def dbl (N θ : Q4 F) : Q4 F := fun k => Theta1.double (N k) (θ k)

def dblIter (N : Q4 F) : ℕ → Q4 F → Q4 F
  | 0, θ => θ
  | n + 1, θ => dblIter N n (dbl N θ)

/-- `Impl.Theta.fill1`, factorwise. -/
def fill (N : Q4 F) : ℕ → List ((Q4 F × Q4 F) × ℕ) → List ((Q4 F × Q4 F) × ℕ)
  | 0, s => s
  | fuel + 1, s =>
    match s with
    | [] => []
    | ((K₁, K₂), o) :: rest =>
      if o = 1 then s
      else
        let m := o / 2
        fill N fuel (((dblIter N m K₁, dblIter N m K₂), o - m) :: ((K₁, K₂), o) :: rest)

/-- The dual null points `(rₖ : sₖ)` of the codomain, read off the kernel points:
`H(K₂²)` in factors 0 and 3, `H(K₁²)` in factors 1 and 2. -/
def codR (K₁ K₂ : Q4 F) : Q4 F :=
  ![Theta1.had (Theta1.sq (K₂ 3)), Theta1.had (Theta1.sq (K₁ 2)),
    Theta1.had (Theta1.sq (K₁ 2)), Theta1.had (Theta1.sq (K₂ 3))]

/-- The theta 2-isogeny on each factor. -/
def eval (R θ : Q4 F) : Q4 F := fun k => Theta1.eval (Theta1.inv (R k)) (θ k)

def nz (x : F × F) : Bool := decide (x.1 ≠ 0) && decide (x.2 ≠ 0)

def nullOK (x : F × F) : Bool :=
  decide ((2 : F) ≠ 0) && nz x && decide (x.1 ^ 2 + x.2 ^ 2 ≠ 0) &&
    decide (x.1 ^ 2 - x.2 ^ 2 ≠ 0)

/-- A step is nondegenerate: the coordinates read by Algorithm 4 are nonzero, and the codomain
null points are nondegenerate. -/
def stepOK (K₁ K₂ : Q4 F) : Bool :=
  (List.finRange 4).all fun k =>
    nz (Theta1.had (Theta1.sq (K₁ k))) && nz (Theta1.had (Theta1.sq (K₂ k))) &&
      nullOK (Theta1.had (codR K₁ K₂ k))

/-- `Impl.Theta.chainStep`, factorwise; `none` on a degenerate step. -/
def chainStep (e : ℕ) :
    Option (Q4 F × List ((Q4 F × Q4 F) × ℕ)) → Option (Q4 F × List ((Q4 F × Q4 F) × ℕ))
  | none => none
  | some (N, s) =>
    match fill N (e + 2) s with
    | [] => some (N, [])
    | ((K₁, K₂), _) :: rest =>
      if stepOK K₁ K₂ then
        some (fun k => Theta1.had (codR K₁ K₂ k),
          rest.map fun ((A, B), o) => ((eval (codR K₁ K₂) A, eval (codR K₁ K₂) B), o - 1))
      else none

/-- `Impl.Theta.isogenyChain`, factorwise: the null points of the codomain. -/
def isogenyChain (N : Q4 F) (T : Q4 F × Q4 F) (e : ℕ) : Option (Q4 F) :=
  ((List.range e).foldl (fun st _ => chainStep e st) (some (N, [(T, e)]))).map (·.1)

theorem nz_spec {x : F × F} (h : nz x = true) : x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  simpa [nz] using h

theorem nullOK_spec {x : F × F} (h : nullOK x = true) : Theta1.Null x.1 x.2 := by
  simp only [nullOK, nz, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h2, ha, hb⟩, hp⟩, hm⟩ := h
  exact ⟨h2, ha, hb, hp, hm⟩

theorem stepOK_spec {K₁ K₂ : Q4 F} (h : stepOK K₁ K₂ = true) (k : Fin 4) :
    nz (Theta1.had (Theta1.sq (K₁ k))) = true ∧ nz (Theta1.had (Theta1.sq (K₂ k))) = true ∧
      nullOK (Theta1.had (codR K₁ K₂ k)) = true := by
  simp only [stepOK, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, true_implies] at h
  exact ⟨(h k).1.1, (h k).1.2, (h k).2⟩

end Chain1

/-! ### Simulation -/

/-- An entry of the implementation's list of points is a nonzero multiple of the product of the
corresponding entry of `Chain1`'s list, with the same order. -/
def EntryRel (x : (P4 F × P4 F) × ℕ) (y : (Q4 F × Q4 F) × ℕ) : Prop :=
  Sim x.1.1 y.1.1 ∧ Sim x.1.2 y.1.2 ∧ x.2 = y.2

omit [DecidableEq F] in
theorem doubleIter_sim {S : Struct4 F} {N : Q4 F} (hS : ProdStruct S N) :
    ∀ (n : ℕ) {X : P4 F} {θ : Q4 F}, Sim X θ → Sim (S.doubleIter n X) (Chain1.dblIter N n θ)
  | 0, _, _, h => h
  | n + 1, _, _, h => doubleIter_sim hS n (hS.double h)

omit [DecidableEq F] in
theorem fill_rel {S : Struct4 F} {N : Q4 F} (hS : ProdStruct S N) :
    ∀ (fuel : ℕ) {s : List ((P4 F × P4 F) × ℕ)} {t : List ((Q4 F × Q4 F) × ℕ)},
      List.Forall₂ EntryRel s t → List.Forall₂ EntryRel (fill1 S fuel s) (Chain1.fill N fuel t)
  | 0, _, _, h => h
  | fuel + 1, _, _, h => by
    cases h with
    | nil => exact List.Forall₂.nil
    | @cons x y s t hxy hst =>
      obtain ⟨⟨K₁, K₂⟩, o⟩ := x
      obtain ⟨⟨k₁, k₂⟩, o'⟩ := y
      obtain ⟨h₁, h₂, ho⟩ := hxy
      simp only at ho; subst ho
      simp only [fill1, Chain1.fill]
      split_ifs
      · exact List.Forall₂.cons ⟨h₁, h₂, rfl⟩ hst
      · exact fill_rel hS fuel (List.Forall₂.cons
          ⟨doubleIter_sim hS _ h₁, doubleIter_sim hS _ h₂, rfl⟩
          (List.Forall₂.cons ⟨h₁, h₂, rfl⟩ hst))

omit [DecidableEq F] in
theorem inv_inv' (x : F × F) : Theta1.inv (Theta1.inv x) = x := by
  simp [Theta1.inv]

/-- **One step of the implementation follows one step of `Chain1`.** -/
theorem chainStep_rel {e : ℕ} {S : Struct4 F} {N N' : Q4 F} {s : List ((P4 F × P4 F) × ℕ)}
    {t t' : List ((Q4 F × Q4 F) × ℕ)} (hS : ProdStruct S N) (hs : List.Forall₂ EntryRel s t)
    (h : Chain1.chainStep e (some (N, t)) = some (N', t')) :
    ProdStruct (Impl.Theta.chainStep e (S, s)).1 N' ∧
      List.Forall₂ EntryRel (Impl.Theta.chainStep e (S, s)).2 t' := by
  have hf := fill_rel hS (e + 2) hs
  simp only [Impl.Theta.chainStep, Chain1.chainStep] at h ⊢
  revert h
  generalize fill1 S (e + 2) s = fs at hf ⊢
  generalize Chain1.fill N (e + 2) t = ft at hf ⊢
  intro h
  cases hf with
  | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hS, List.Forall₂.nil⟩
  | @cons x y rest rest' hxy hrest =>
    obtain ⟨⟨K₁, K₂⟩, o⟩ := x
    obtain ⟨⟨k₁, k₂⟩, o'⟩ := y
    obtain ⟨h₁, h₂, -⟩ := hxy
    simp only at h ⊢
    split_ifs at h with hok
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hk := Chain1.stepOK_spec hok
    set R := Chain1.codR k₁ k₂ with hR
    have hR0 : ∀ k, (R k).1 ≠ 0 ∧ (R k).2 ≠ 0 := by
      intro k
      fin_cases k
      · exact Chain1.nz_spec (hk 3).2.1
      · exact Chain1.nz_spec (hk 2).1
      · exact Chain1.nz_spec (hk 2).1
      · exact Chain1.nz_spec (hk 3).2.1
    have hI : Sim (weilCodomain K₁.sq.had K₂.sq.had) fun k => Theta1.inv (R k) :=
      weilCodomain_sim (μ := 1) (ν := 1) hR0 rfl rfl h₁.sq.had h₂.sq.had
        (fun k => Chain1.nz_spec (hk k).1) (fun k => Chain1.nz_spec (hk k).2.1)
        (by simp [hR, Chain1.codR]) (by simp [hR, Chain1.codR])
    refine ⟨?_, ?_⟩
    · have := prodStruct_ofInvDual hI
        (fun k => ⟨by simpa [Theta1.inv] using (hR0 k).1, by simpa [Theta1.inv] using (hR0 k).2⟩)
        (by simp only [hR, Chain1.codR]; rfl) (by simp only [hR, Chain1.codR]; rfl)
        (fun k => by rw [inv_inv']; exact Chain1.nullOK_spec (hk k).2.2)
      simp only [inv_inv'] at this
      exact this
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hrest.imp fun {x y} hxy => ?_
      obtain ⟨⟨A, B⟩, o⟩ := x
      obtain ⟨⟨a, b⟩, o'⟩ := y
      obtain ⟨hA, hB, ho⟩ := hxy
      exact ⟨hI.isogenyEval hA, hI.isogenyEval hB, by simp only at ho ⊢; rw [ho]⟩

theorem foldl_none {e : ℕ} (l : List ℕ) :
    l.foldl (fun st _ => Chain1.chainStep (F := F) e st) none = none := by
  induction l with
  | nil => rfl
  | cons _ l ih => exact ih

theorem foldl_rel {e : ℕ} :
    ∀ (l : List ℕ) {S : Struct4 F} {s : List ((P4 F × P4 F) × ℕ)} {N N' : Q4 F}
      {t t' : List ((Q4 F × Q4 F) × ℕ)}, ProdStruct S N → List.Forall₂ EntryRel s t →
      l.foldl (fun st _ => Chain1.chainStep e st) (some (N, t)) = some (N', t') →
      ProdStruct (l.foldl (fun st _ => Impl.Theta.chainStep e st) (S, s)).1 N'
  | [], _, _, _, _, _, _, hS, _, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hS
  | _ :: l, S, s, N, N', t, t', hS, hs, h => by
    simp only [List.foldl_cons] at h ⊢
    cases h1 : Chain1.chainStep e (some (N, t)) with
    | none => rw [h1, foldl_none] at h; cases h
    | some st₁ =>
      rw [h1] at h
      obtain ⟨N₁, t₁⟩ := st₁
      obtain ⟨hS₁, hs₁⟩ := chainStep_rel hS hs h1
      exact foldl_rel l hS₁ hs₁ h

/-- **`Impl.Theta.isogenyChain` on products follows `Chain1`.** If the implementation starts from
a product theta structure for the null points `N` and kernel points that are nonzero multiples
of the product points `τ`, and the factorwise chain `Chain1.isogenyChain N τ e` succeeds with
null points `N'`, then the implementation returns a product theta structure for `N'`: its
null point is a nonzero multiple of `prod4 N'`. -/
theorem isogenyChain_prod {S : Struct4 F} {N : Q4 F} (hS : ProdStruct S N)
    {T : P4 F × P4 F} {τ : Q4 F × Q4 F} (h₁ : Sim T.1 τ.1) (h₂ : Sim T.2 τ.2) {e : ℕ}
    {N' : Q4 F} (h : Chain1.isogenyChain N τ e = some N') :
    ProdStruct (Impl.Theta.isogenyChain S T e) N' := by
  simp only [Chain1.isogenyChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨N'', t'⟩, h, rfl⟩ := h
  have e1 : EntryRel (T, e) (τ, e) := ⟨h₁, h₂, rfl⟩
  have key := foldl_rel (e := e) (List.range e) hS (List.Forall₂.cons e1 List.Forall₂.nil) h
  unfold Impl.Theta.isogenyChain
  exact key

/-- The implementation's chain from the symmetric product null point `prod4 N` and product
kernel points: its codomain null point is a nonzero multiple of `prod4 N'`. -/
theorem isogenyChain_ofNull_prod {N : Q4 F} (hN : ∀ k, Theta1.Null (N k).1 (N k).2)
    (h03 : N 3 = N 0) (h12 : N 2 = N 1) (τ : Q4 F × Q4 F) {e : ℕ} {N' : Q4 F}
    (h : Chain1.isogenyChain N τ e = some N') :
    Sim (Impl.Theta.isogenyChain (Struct4.ofNull (prod4 N)) (prod4 τ.1, prod4 τ.2) e).null N' :=
  have h₁ : Sim (prod4 τ.1, prod4 τ.2).1 τ.1 := sim_prod4 τ.1
  have h₂ : Sim (prod4 τ.1, prod4 τ.2).2 τ.2 := sim_prod4 τ.2
  (isogenyChain_prod (prodStruct_ofNull hN h03 h12) h₁ h₂ h).null

/-! ### `Chain1` is two dimension-1 chains

Factor 2 of `Chain1` only sees factor 2 of the first kernel point, and factor 3 only factor 3
of the second (`codR`); factors 1 and 0 copy their null points. So on null points, `Chain1` is
the dimension-1 chain `Theta1.Chain.chain` run twice (`isogenyChain_eq`), and by
`Theta1.Chain.chain_hom` each run is a chain of theta 2-isogenies with kernel `⟨[4]T⟩`. -/

namespace Chain1

/-- Factor `k` of the component `c` of a list entry. -/
def proj (c : Q4 F × Q4 F → Q4 F) (k : Fin 4) (x : (Q4 F × Q4 F) × ℕ) : (F × F) × ℕ :=
  (c x.1 k, x.2)

omit [DecidableEq F] in
theorem dblIter_apply (N : Q4 F) (k : Fin 4) :
    ∀ (n : ℕ) (θ : Q4 F), dblIter N n θ k = Theta1.Chain.dblIter (N k) n (θ k)
  | 0, _ => rfl
  | n + 1, θ => dblIter_apply N k n (dbl N θ)

omit [DecidableEq F] in
theorem fill_proj (N : Q4 F) {c : Q4 F × Q4 F → Q4 F}
    (hc : ∀ (f : Q4 F → Q4 F) (p : Q4 F × Q4 F), c (f p.1, f p.2) = f (c p)) (k : Fin 4) :
    ∀ (fuel : ℕ) (t : List ((Q4 F × Q4 F) × ℕ)),
      (fill N fuel t).map (proj c k) = Theta1.Chain.fill (N k) fuel (t.map (proj c k))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, ((K₁, K₂), o) :: rest => by
    simp only [fill, Theta1.Chain.fill, List.map_cons, proj]
    split_ifs
    · rfl
    · rw [fill_proj N hc k fuel]
      simp only [List.map_cons, proj, hc (dblIter N (o / 2)) (K₁, K₂), dblIter_apply]

theorem chainStep_proj {N : Q4 F} {c : Q4 F × Q4 F → Q4 F}
    (hc : ∀ (f : Q4 F → Q4 F) (p : Q4 F × Q4 F), c (f p.1, f p.2) = f (c p)) {k : Fin 4}
    (hR : ∀ K₁ K₂ : Q4 F, codR K₁ K₂ k = Theta1.had (Theta1.sq (c (K₁, K₂) k))) {e : ℕ}
    {t : List ((Q4 F × Q4 F) × ℕ)} {N' : Q4 F} {t' : List ((Q4 F × Q4 F) × ℕ)}
    (h : chainStep e (some (N, t)) = some (N', t')) :
    Theta1.Chain.step e (N k, t.map (proj c k)) = (N' k, t'.map (proj c k)) := by
  simp only [chainStep] at h
  simp only [Theta1.Chain.step]
  rw [← fill_proj N hc k]
  revert h
  generalize fill N (e + 2) t = ft
  intro h
  rcases ft with _ | ⟨⟨⟨K₁, K₂⟩, o⟩, rest⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp only at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.map_cons, List.map_map, proj, hR]
    refine Prod.ext rfl (List.map_congr_left fun x _ => ?_)
    obtain ⟨⟨A, B⟩, o'⟩ := x
    show (Theta1.eval (Theta1.inv (Theta1.had (Theta1.sq (c (K₁, K₂) k)))) (c (A, B) k), o' - 1) =
      (c (eval (codR K₁ K₂) A, eval (codR K₁ K₂) B) k, o' - 1)
    rw [hc (eval (codR K₁ K₂)) (A, B), ← hR]
    rfl

theorem chainStep_sym {e : ℕ} {N : Q4 F} {t : List ((Q4 F × Q4 F) × ℕ)} {N' : Q4 F}
    {t' : List ((Q4 F × Q4 F) × ℕ)} (h03 : N 3 = N 0) (h12 : N 2 = N 1)
    (h : chainStep e (some (N, t)) = some (N', t')) : N' 3 = N' 0 ∧ N' 2 = N' 1 := by
  simp only [chainStep] at h
  revert h
  generalize fill N (e + 2) t = ft
  intro h
  rcases ft with _ | ⟨⟨⟨K₁, K₂⟩, o⟩, rest⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h03, h12⟩
  · simp only at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem foldl_proj {e : ℕ} {c : Q4 F × Q4 F → Q4 F}
    (hc : ∀ (f : Q4 F → Q4 F) (p : Q4 F × Q4 F), c (f p.1, f p.2) = f (c p)) {k : Fin 4}
    (hR : ∀ K₁ K₂ : Q4 F, codR K₁ K₂ k = Theta1.had (Theta1.sq (c (K₁, K₂) k))) :
    ∀ (l : List ℕ) {N N' : Q4 F} {t t' : List ((Q4 F × Q4 F) × ℕ)},
      l.foldl (fun st _ => chainStep e st) (some (N, t)) = some (N', t') →
      l.foldl (fun st _ => Theta1.Chain.step e st) (N k, t.map (proj c k)) =
        (N' k, t'.map (proj c k)) ∧ (N 3 = N 0 → N 2 = N 1 → N' 3 = N' 0 ∧ N' 2 = N' 1)
  | [], _, _, _, _, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun h03 h12 => ⟨h03, h12⟩⟩
  | _ :: l, N, N', t, t', h => by
    simp only [List.foldl_cons] at h ⊢
    cases h1 : chainStep e (some (N, t)) with
    | none => rw [h1, foldl_none] at h; cases h
    | some st₁ =>
      rw [h1] at h
      obtain ⟨N₁, t₁⟩ := st₁
      rw [chainStep_proj hc hR h1]
      obtain ⟨h2, h3⟩ := foldl_proj hc hR l h
      exact ⟨h2, fun h03 h12 => h3 (chainStep_sym h03 h12 h1).1 (chainStep_sym h03 h12 h1).2⟩

/-- **`Chain1` is two dimension-1 chains.** If `Chain1.isogenyChain N τ e = some N'`, then
`N'` is `(N'₃, N'₂, N'₂, N'₃)` (for a symmetric `N`), where `N'₂` is the dimension-1 chain
from `N 2` with kernel point `τ.1 2`, and `N'₃` the one from `N 3` with kernel point `τ.2 3`. -/
theorem isogenyChain_eq {N : Q4 F} (h03 : N 3 = N 0) (h12 : N 2 = N 1) {τ : Q4 F × Q4 F}
    {e : ℕ} {N' : Q4 F} (h : isogenyChain N τ e = some N') :
    N' 2 = Theta1.Chain.chain (N 2) (τ.1 2) e ∧ N' 3 = Theta1.Chain.chain (N 3) (τ.2 3) e ∧
      N' 3 = N' 0 ∧ N' 2 = N' 1 := by
  simp only [isogenyChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨N'', t'⟩, h, rfl⟩ := h
  obtain ⟨h2, hs⟩ := foldl_proj (c := Prod.fst) (k := 2) (fun _ _ => rfl) (fun _ _ => rfl)
    (List.range e) h
  obtain ⟨h3, -⟩ := foldl_proj (c := Prod.snd) (k := 3) (fun _ _ => rfl) (fun _ _ => rfl)
    (List.range e) h
  refine ⟨?_, ?_, hs h03 h12⟩
  · simp only [Theta1.Chain.chain, List.map_cons, List.map_nil, proj] at h2 ⊢
    rw [h2]
  · simp only [Theta1.Chain.chain, List.map_cons, List.map_nil, proj] at h3 ⊢
    rw [h3]

/-! #### Diagonal kernel points: `Chain1` always succeeds -/

theorem nz_of {x : F × F} (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) : nz x = true := by simp [nz, h1, h2]

theorem nullOK_of {x : F × F} (h : Theta1.Null x.1 x.2) : nullOK x = true := by
  simp [nullOK, nz, h.two, h.a0, h.b0, h.plus, h.minus]

omit [DecidableEq F] in
theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ k, P k := by
  intro k; fin_cases k <;> assumption

/-- The entries of the list are diagonal: `(A, A)` with `A = (θ₀, θ₁, θ₁, θ₀)`. -/
def Diag (t : List ((Q4 F × Q4 F) × ℕ)) : Prop :=
  ∀ x ∈ t, x.1.2 = x.1.1 ∧ x.1.1 3 = x.1.1 0 ∧ x.1.1 2 = x.1.1 1

omit [DecidableEq F] in
theorem fill_diag {N : Q4 F} (h03 : N 3 = N 0) (h12 : N 2 = N 1) :
    ∀ (fuel : ℕ) (t : List ((Q4 F × Q4 F) × ℕ)), Diag t → Diag (fill N fuel t)
  | 0, _, h => h
  | _ + 1, [], h => h
  | fuel + 1, ((K₁, K₂), o) :: rest, h => by
    simp only [fill]
    split_ifs
    · exact h
    · refine fill_diag h03 h12 fuel _ fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨e, h3, h2⟩ := h _ List.mem_cons_self
        simp only at e h3 h2 ⊢
        subst e
        refine ⟨rfl, ?_, ?_⟩ <;> simp only [dblIter_apply, h03, h12, h3, h2]
      · exact h x hx

/-- With diagonal kernel points and nondegenerate dimension-1 chains, `Chain1` never fails. -/
theorem foldl_diag {a₁ b₁ a₀ b₀ : F} (T₁ : (Mont (Theta1.montA a₁ b₁)).toAffine.Point)
    (T₀ : (Mont (Theta1.montA a₀ b₀)).toAffine.Point) {e : ℕ} :
    ∀ (l : List ℕ) (n : ℕ) {N : Q4 F} {t : List ((Q4 F × Q4 F) × ℕ)}, l.length ≤ n → n ≤ e →
      N 3 = N 0 → N 2 = N 1 → Diag t →
      Theta1.Chain.Good T₁ n (N 2, t.map (proj Prod.fst 2)) →
      Theta1.Chain.Good T₀ n (N 3, t.map (proj Prod.snd 3)) →
      ∃ N' t', l.foldl (fun st _ => chainStep e st) (some (N, t)) = some (N', t')
  | [], _, N, t, _, _, _, _, _, _, _ => ⟨N, t, rfl⟩
  | _ :: l, n, N, t, hl, hn, h03, h12, hd, hG₁, hG₀ => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hl; omega⟩
    obtain ⟨K₁, r₁, hf₁, hr₁, hs₁, hN₁⟩ := Theta1.Chain.good_head T₁ hn hG₁
    obtain ⟨K₀, r₀, hf₀, hr₀, hs₀, hN₀⟩ := Theta1.Chain.good_head T₀ hn hG₀
    have hf₁' : (fill N (e + 2) t).map (proj Prod.fst 2) = (K₁, 1) :: r₁ :=
      (fill_proj N (c := Prod.fst) (fun _ _ => rfl) 2 (e + 2) t).trans hf₁
    have hf₀' : (fill N (e + 2) t).map (proj Prod.snd 3) = (K₀, 1) :: r₀ :=
      (fill_proj N (c := Prod.snd) (fun _ _ => rfl) 3 (e + 2) t).trans hf₀
    have hD := fill_diag h03 h12 (e + 2) t hd
    have hstep : ∃ N₁ t₁, chainStep e (some (N, t)) = some (N₁, t₁) ∧ N₁ 3 = N₁ 0 ∧
        N₁ 2 = N₁ 1 ∧ Diag t₁ := by
      simp only [chainStep]
      revert hf₁' hf₀' hD
      generalize fill N (e + 2) t = ft
      intro hf₁' hf₀' hD
      rcases ft with _ | ⟨⟨⟨A, B⟩, o⟩, rest⟩
      · simp at hf₁'
      simp only [List.map_cons, proj, List.cons.injEq, Prod.mk.injEq] at hf₁' hf₀'
      obtain ⟨hB, hA3, hA2⟩ := hD _ List.mem_cons_self
      simp only at hB hA3 hA2
      subst B
      have n2 : nz (Theta1.had (Theta1.sq (A 2))) = true := by rw [hf₁'.1.1]; exact nz_of hr₁ hs₁
      have n3 : nz (Theta1.had (Theta1.sq (A 3))) = true := by rw [hf₀'.1.1]; exact nz_of hr₀ hs₀
      have o2 : nullOK (Theta1.had (Theta1.had (Theta1.sq (A 2)))) = true := by
        rw [hf₁'.1.1]; exact nullOK_of hN₁
      have o3 : nullOK (Theta1.had (Theta1.had (Theta1.sq (A 3)))) = true := by
        rw [hf₀'.1.1]; exact nullOK_of hN₀
      have hok : stepOK A A = true := by
        simp only [stepOK, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, true_implies]
        refine fin4_cases ?_ ?_ ?_ ?_
        · rw [← hA3]; exact ⟨⟨n3, n3⟩, o3⟩
        · rw [← hA2]; exact ⟨⟨n2, n2⟩, o2⟩
        · exact ⟨⟨n2, n2⟩, o2⟩
        · exact ⟨⟨n3, n3⟩, o3⟩
      simp only [hok, ↓reduceIte]
      refine ⟨_, _, rfl, rfl, rfl, fun x hx => ?_⟩
      obtain ⟨⟨⟨X, Y⟩, o'⟩, hx0, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hY, hX3, hX2⟩ := hD _ (List.mem_cons_of_mem _ hx0)
      simp only at hY hX3 hX2 ⊢
      subst Y
      exact ⟨rfl, by simp only [eval, hX3]; rfl, by simp only [eval, hX2]; rfl⟩
    obtain ⟨N₁, t₁, h1, s03, s12, hd₁⟩ := hstep
    simp only [List.foldl_cons]
    rw [h1]
    have hG₁' := Theta1.Chain.step_spec T₁ hn hG₁
    have hG₀' := Theta1.Chain.step_spec T₀ hn hG₀
    rw [chainStep_proj (c := Prod.fst) (k := 2) (fun _ _ => rfl) (fun _ _ => rfl) h1] at hG₁'
    rw [chainStep_proj (c := Prod.snd) (k := 3) (fun _ _ => rfl) (fun _ _ => rfl) h1] at hG₀'
    exact foldl_diag T₁ T₀ l m (by simp only [List.length_cons] at hl; omega) (by omega) s03 s12
      hd₁ hG₁' hG₀'

end Chain1

/-- **`Impl.Theta.isogenyChain` on products computes a product of chains of theta
2-isogenies, with kernels `⟨[4]T₀⟩` and `⟨[4]T₁⟩`.** Start from the symmetric product
`E₀ × E₁ × E₁ × E₀` (`N 3 = N 0`, `N 2 = N 1`) and product kernel points `τ`. Let factor 2 of
`τ.1` represent `T₁ ∈ E₁` and factor 3 of `τ.2` represent `T₀ ∈ E₀`, with `[2^e]Tⱼ` of theta
coordinates `(x : 0)`, i.e. `[2^e]Tⱼ = (a/b, y)`. If the factorwise chain succeeds with null
points `N'`, then the implementation returns a theta structure of `E'₀ × E'₁ × E'₁ × E'₀`
(null point a nonzero multiple of `prod4 N'`), where each `E'ⱼ` is nondegenerate and is the
codomain of a group homomorphism `Φⱼ : Eⱼ(F) →+ E'ⱼ(F)` with kernel exactly `⟨[4]Tⱼ⟩` (the
composite of the `e` theta 2-isogenies of the chain). -/
theorem isogenyChain_prod_hom {N : Q4 F} (hN : ∀ k, Theta1.Null (N k).1 (N k).2)
    (h03 : N 3 = N 0) (h12 : N 2 = N 1) (τ : Q4 F × Q4 F) {e : ℕ} {N' : Q4 F}
    (h : Chain1.isogenyChain N τ e = some N')
    {T₁ : (Mont (Theta1.montA (N 2).1 (N 2).2)).toAffine.Point}
    (h₁ : Theta1.ThetaRep (N 2).1 (N 2).2 T₁ (τ.1 2))
    (hT₁ : ∃ y h', (2 ^ e : ℕ) • T₁ = .some ((N 2).1 / (N 2).2) y h')
    {T₀ : (Mont (Theta1.montA (N 3).1 (N 3).2)).toAffine.Point}
    (h₀ : Theta1.ThetaRep (N 3).1 (N 3).2 T₀ (τ.2 3))
    (hT₀ : ∃ y h', (2 ^ e : ℕ) • T₀ = .some ((N 3).1 / (N 3).2) y h') :
    Sim (Impl.Theta.isogenyChain (Struct4.ofNull (prod4 N)) (prod4 τ.1, prod4 τ.2) e).null N' ∧
      N' 3 = N' 0 ∧ N' 2 = N' 1 ∧ (∀ k, Theta1.Null (N' k).1 (N' k).2) ∧
      (∃ Φ₀ : (Mont (Theta1.montA (N 3).1 (N 3).2)).toAffine.Point →+
          (Mont (Theta1.montA (N' 3).1 (N' 3).2)).toAffine.Point,
        Φ₀.ker = AddSubgroup.zmultiples ((4 : ℕ) • T₀)) ∧
      ∃ Φ₁ : (Mont (Theta1.montA (N 2).1 (N 2).2)).toAffine.Point →+
          (Mont (Theta1.montA (N' 2).1 (N' 2).2)).toAffine.Point,
        Φ₁.ker = AddSubgroup.zmultiples ((4 : ℕ) • T₁) := by
  obtain ⟨e2, e3, s03, s12⟩ := Chain1.isogenyChain_eq h03 h12 h
  obtain ⟨hn₁, Φ₁, hk₁⟩ := Theta1.Chain.chain_hom (hN 2) h₁ hT₁
  obtain ⟨hn₀, Φ₀, hk₀⟩ := Theta1.Chain.chain_hom (hN 3) h₀ hT₀
  refine ⟨isogenyChain_ofNull_prod hN h03 h12 τ h, s03, s12, fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · show Theta1.Null (N' 0).1 (N' 0).2
      rw [← s03, e3]; exact hn₀
    · show Theta1.Null (N' 1).1 (N' 1).2
      rw [← s12, e2]; exact hn₁
    · show Theta1.Null (N' 2).1 (N' 2).2
      rw [e2]; exact hn₁
    · show Theta1.Null (N' 3).1 (N' 3).2
      rw [e3]; exact hn₀
  · rw [e3]; exact ⟨Φ₀, hk₀⟩
  · rw [e2]; exact ⟨Φ₁, hk₁⟩

/-- **`Impl.Theta.isogenyChain` on products, unconditionally.** Start from the symmetric
product `E₀ × E₁ × E₁ × E₀` and the diagonal kernel points `T = (σ, σ)`,
`σ = (θ₀, θ₁, θ₁, θ₀)`, where `θ₀` represents `T₀ ∈ E₀` and `θ₁` represents `T₁ ∈ E₁`, with
`[2^e]Tⱼ = (a/b, y)` (`[2^e]Tⱼ` has theta coordinates `(x : 0)`). Then the implementation's
chain returns a theta structure of `E'₀ × E'₁ × E'₁ × E'₀` (its null point is a nonzero
multiple of `prod4 N'`), where `E'ⱼ` is the codomain of the dimension-1 chain from `Eⱼ` with
kernel point `θⱼ`, and there are group homomorphisms `Φⱼ : Eⱼ(F) →+ E'ⱼ(F)` with kernel
exactly `⟨[4]Tⱼ⟩`. No step of the chain is degenerate. -/
theorem isogenyChain_diag_hom {N : Q4 F} (hN : ∀ k, Theta1.Null (N k).1 (N k).2)
    (h03 : N 3 = N 0) (h12 : N 2 = N 1) {θ₀ θ₁ : F × F}
    {T₀ : (Mont (Theta1.montA (N 3).1 (N 3).2)).toAffine.Point}
    (h₀ : Theta1.ThetaRep (N 3).1 (N 3).2 T₀ θ₀) {e : ℕ}
    (hT₀ : ∃ y h', (2 ^ e : ℕ) • T₀ = .some ((N 3).1 / (N 3).2) y h')
    {T₁ : (Mont (Theta1.montA (N 2).1 (N 2).2)).toAffine.Point}
    (h₁ : Theta1.ThetaRep (N 2).1 (N 2).2 T₁ θ₁)
    (hT₁ : ∃ y h', (2 ^ e : ℕ) • T₁ = .some ((N 2).1 / (N 2).2) y h') :
    ∃ N' : Q4 F,
      Sim (Impl.Theta.isogenyChain (Struct4.ofNull (prod4 N))
        (prod4 ![θ₀, θ₁, θ₁, θ₀], prod4 ![θ₀, θ₁, θ₁, θ₀]) e).null N' ∧
      N' 2 = Theta1.Chain.chain (N 2) θ₁ e ∧ N' 3 = Theta1.Chain.chain (N 3) θ₀ e ∧
      N' 3 = N' 0 ∧ N' 2 = N' 1 ∧ (∀ k, Theta1.Null (N' k).1 (N' k).2) ∧
      (∃ Φ₀ : (Mont (Theta1.montA (N 3).1 (N 3).2)).toAffine.Point →+
          (Mont (Theta1.montA (N' 3).1 (N' 3).2)).toAffine.Point,
        Φ₀.ker = AddSubgroup.zmultiples ((4 : ℕ) • T₀)) ∧
      ∃ Φ₁ : (Mont (Theta1.montA (N 2).1 (N 2).2)).toAffine.Point →+
          (Mont (Theta1.montA (N' 2).1 (N' 2).2)).toAffine.Point,
        Φ₁.ker = AddSubgroup.zmultiples ((4 : ℕ) • T₁) := by
  set σ : Q4 F := ![θ₀, θ₁, θ₁, θ₀] with hσ
  obtain ⟨N', h⟩ : ∃ N', Chain1.isogenyChain N (σ, σ) e = some N' := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact ⟨N, rfl⟩
    have hd : Chain1.Diag [((σ, σ), e)] := by
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨N'', t', hf⟩ := Chain1.foldl_diag T₁ T₀ (List.range e) e
      (by rw [List.length_range]) le_rfl h03 h12 hd
      (Theta1.Chain.good_init T₁ (hN 2) h₁ he hT₁) (Theta1.Chain.good_init T₀ (hN 3) h₀ he hT₀)
    exact ⟨N'', by simp only [Chain1.isogenyChain, hf, Option.map_some]⟩
  obtain ⟨e2, e3, -, -⟩ := Chain1.isogenyChain_eq h03 h12 h
  obtain ⟨hs, s03, s12, hnull, hΦ₀, hΦ₁⟩ := isogenyChain_prod_hom hN h03 h12 (σ, σ) h h₁ hT₁ h₀ hT₀
  exact ⟨N', hs, e2, e3, s03, s12, hnull, hΦ₀, hΦ₁⟩

/-! `Chain1` can succeed: over `𝔽₂₃`, from the null point `(1 : 9)` on every factor and the
kernel points `(16 : 21)`, one step returns the codomain null points `H(H((16 : 21)⊙²))`. -/
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

example : Chain1.isogenyChain (F := ZMod 23) (fun _ => (1, 9))
    (fun _ => (16, 21), fun _ => (16, 21)) 1 = some fun _ => (6, 8) := by
  decide

/-! The hypotheses of `isogenyChain_diag_hom` are satisfiable. On the curve `E₉ : y² = x³ + 9x² + x`
of the null point `(1 : 9)` over `𝔽₂₃`, the theta point `(16 : 21)` represents `T = (10, 1)`,
and `[2]T = (1/9, y)` (by `Theta1.kernel_cond_iff`). So `isogenyChain_diag_hom` applies with
`e = 1`: the implementation's chain from `E₉⁴` with kernel points `(16 : 21)` computes a
2-isogeny with kernel `⟨[4]T⟩` on each factor. -/

theorem montA_ex : Theta1.montA (1 : ZMod 23) 9 = 9 := by
  rw [Theta1.montA, div_eq_iff (by decide)]; decide

theorem null_ex : Theta1.Null (1 : ZMod 23) 9 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem rep_ex : Theta1.ThetaRep (1 : ZMod 23) 9
    (.some 10 1 (null_ex.ell.nonsingular (by rw [montA_ex]; decide))) (16, 21) :=
  ⟨by simp only [Theta1.toMont]; decide, by simp only [Theta1.toMont]; decide⟩

theorem two_nsmul_ex : ∃ y h', (2 ^ 1 : ℕ) •
    (WeierstrassCurve.Affine.Point.some (W' := (Mont (Theta1.montA (1 : ZMod 23) 9)).toAffine)
      10 1 (null_ex.ell.nonsingular (by rw [montA_ex]; decide))) = .some (1 / 9) y h' := by
  rw [pow_one]
  exact (Theta1.kernel_cond_iff null_ex rep_ex).mp (by decide)

example := isogenyChain_diag_hom (N := fun _ => ((1 : ZMod 23), 9)) (fun _ => null_ex) rfl rfl
  rep_ex two_nsmul_ex rep_ex two_nsmul_ex

end MikeVerification.Refine.ThetaProduct
