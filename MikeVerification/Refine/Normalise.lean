import MikeVerification.Impl.Mike
import MikeVerification.Refine.IsogenyChain
import MikeVerification.Math.Normalise
import MikeVerification.Math.IsogenyChainHom
open WeierstrassCurve WeierstrassCurve.Affine

/-!
# Refinement: `normalise` is `NormaliseMontgomery` (Remark 4.1)

`Impl.Mike.normalise` takes a representative `R` of the abscissa `t` of a point of order 4 on a
Montgomery curve `E_A` (whose double is not `(0, 0)`), computes three coefficients, their
opposites and the conjugates of these six, and returns the largest for the order `keyLt`.

`normalise_spec` says what the result is, with no reference to `t` (`IsNormalised`):
`normalise R` is the largest `c` with `c² ≠ 4` such that `E_c` has the `j`-invariant of `E_A` or
its Frobenius conjugate.
So the public key determines the `j`-invariant of the curve up to conjugation, and depends on
nothing else (`normalise_eq_of_jMont`).

Consequences for the protocol:

* `publicKey_normalised`: the public key of KeyGen is the canonical Montgomery coefficient of
  the codomain of the 4-isogeny chain (`Refine.IsogenyChain`);
* `publicKey_isogeny`: that codomain is the target of a group homomorphism
  `E_{M,0}(𝔽_{p²}) →+ E_{A'}(𝔽_{p²})` with kernel exactly `⟨[4]K⟩`, `K = P₀ + [x]Q₀`
  (`Math.Isogeny4.chain_hom`);
* `canonical_check`: an honest public key passes the canonical-key check of `sharedCodomain`
  (`mike_rs`'s `is_canonical_pk`), whenever `kernelData` succeeds on it.
-/

namespace MikeVerification.Refine.Normalise
open Impl Impl.Mike Math Math.Isogeny4 Math.Montgomery Refine.Curve Refine.IsogenyChain

variable {p : ℕ}

/-! ### The order on public keys -/

theorem keyLt_iff (x y : Fp2 p) : Fp2.keyLt x y = true ↔
    x.im.val < y.im.val ∨ (x.im.val = y.im.val ∧ x.re.val < y.re.val) := by
  simp [Fp2.keyLt]

theorem keyLt_trans {x y z : Fp2 p} (h : Fp2.keyLt x y = true) (h' : Fp2.keyLt y z = true) :
    Fp2.keyLt x z = true := by
  rw [keyLt_iff] at *; omega

theorem keyLt_irrefl (x : Fp2 p) : Fp2.keyLt x x = false := by
  rw [← Bool.not_eq_true, keyLt_iff]; omega

/-- `keyLt` is a strict total order. -/
theorem eq_of_keyLt_eq_false [NeZero p] {x y : Fp2 p} (h : Fp2.keyLt x y = false)
    (h' : Fp2.keyLt y x = false) : x = y := by
  rw [← Bool.not_eq_true, keyLt_iff] at h h'
  ext
  · exact ZMod.val_injective p (by omega)
  · exact ZMod.val_injective p (by omega)

theorem keyMax_mem : ∀ (xs : List (Fp2 p)) (d : Fp2 p), Fp2.keyMax d xs ∈ d :: xs
  | [], d => by simp [Fp2.keyMax]
  | x :: xs, d => by
    have ih := keyMax_mem xs x
    simp only [Fp2.keyMax]
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ih

/-- `keyMax` returns a largest element. -/
theorem keyMax_max : ∀ (xs : List (Fp2 p)) (d y : Fp2 p), y ∈ d :: xs →
    Fp2.keyLt (Fp2.keyMax d xs) y = false
  | [], d, y, hy => by
    rw [List.mem_singleton.mp hy]; exact keyLt_irrefl _
  | x :: xs, d, y, hy => by
    have ih := keyMax_max xs x
    simp only [Fp2.keyMax]
    split_ifs with hlt
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact keyLt_irrefl _
      · by_contra hc
        rw [Bool.not_eq_false] at hc
        have := keyLt_trans hlt hc
        rw [ih y hy] at this
        exact absurd this (by simp)
    · rcases List.mem_cons.mp hy with rfl | hy
      · simpa using hlt
      · exact ih y hy

/-! ### Conjugation -/

/-- Conjugation (the Frobenius of `𝔽_{p²}/𝔽_p`) as a ring homomorphism. -/
def conjHom : Fp2 p →+* Fp2 p where
  toFun := Fp2.conj
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp; ring

theorem conj_conj (x : Fp2 p) : Fp2.conj (Fp2.conj x) = x := by ext <;> simp

variable [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))]

private theorem h2 : (2 : Fp2 p) ≠ 0 := Torsion.two_ne_zero

private theorem hi : (Fp2.i : Fp2 p) ^ 2 = -1 := by rw [sq]; exact Fp2.i_mul_i

/-- The `j`-invariant of the conjugate curve is the conjugate `j`-invariant. -/
theorem jMont_conj (c : Fp2 p) : jMont (Fp2.conj c) = Fp2.conj (jMont c) := by
  show jMont (conjHom c) = conjHom (jMont c)
  simp only [jMont, map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem conj_sq_ne {c : Fp2 p} (h : c ^ 2 ≠ 4) : Fp2.conj c ^ 2 ≠ 4 := by
  intro h'
  apply h
  have := congrArg conjHom h'
  rw [map_pow, map_ofNat] at this
  rwa [show conjHom (Fp2.conj c) = c from conj_conj c] at this

/-! ### The candidates -/

/-- The six coefficients computed by `normalise`. -/
def six (K : XOnly.KPt p) : List (Fp2 p) :=
  [coeffOf4 K.1 K.2, coeffOf4 (K.1 + K.2) (K.1 - K.2),
    coeffOf4 ((K.1 + K.2) * Fp2.i + (K.1 - K.2)) ((K.1 + K.2) + Fp2.i * (K.1 - K.2)),
    -coeffOf4 K.1 K.2, -coeffOf4 (K.1 + K.2) (K.1 - K.2),
    -coeffOf4 ((K.1 + K.2) * Fp2.i + (K.1 - K.2)) ((K.1 + K.2) + Fp2.i * (K.1 - K.2))]

omit [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))] in
/-- `normalise` is the largest of the six candidates and their conjugates. -/
theorem normalise_eq (K : XOnly.KPt p) :
    normalise K = Fp2.keyMax (coeffOf4 K.1 K.2) (six K ++ (six K).map Fp2.conj) := rfl

theorem coeffOf4_eq (a b : Fp2 p) : coeffOf4 a b = -2 * (a ^ 4 + b ^ 4) / (a ^ 4 - b ^ 4) := rfl

theorem cand0 {R : XOnly.KPt p} {t : Fp2 p} (hR : Rep R t) : coeffOf4 R.1 R.2 = c0 t := by
  obtain ⟨hZ, hX⟩ := hR
  rw [coeffOf4_eq, hX, c0, show (t * R.2) ^ 4 + R.2 ^ 4 = (t ^ 4 + 1) * R.2 ^ 4 by ring,
    show (t * R.2) ^ 4 - R.2 ^ 4 = (t ^ 4 - 1) * R.2 ^ 4 by ring, ← mul_assoc,
    mul_div_mul_right _ _ (pow_ne_zero 4 hZ)]

theorem cand1 {R : XOnly.KPt p} {t : Fp2 p} (hR : Rep R t) :
    coeffOf4 (R.1 + R.2) (R.1 - R.2) = c1 t := by
  obtain ⟨hZ, hX⟩ := hR
  have h4 : (4 : Fp2 p) * R.2 ^ 4 ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero 4 hZ)
    rw [show (4 : Fp2 p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [coeffOf4_eq, hX, c1,
    show -2 * ((t * R.2 + R.2) ^ 4 + (t * R.2 - R.2) ^ 4) =
      -(t ^ 4 + 6 * t ^ 2 + 1) * (4 * R.2 ^ 4) by ring,
    show (t * R.2 + R.2) ^ 4 - (t * R.2 - R.2) ^ 4 = 2 * t * (t ^ 2 + 1) * (4 * R.2 ^ 4) by ring,
    mul_div_mul_right _ _ h4]

theorem cand2 {R : XOnly.KPt p} {t : Fp2 p} (hR : Rep R t) :
    coeffOf4 ((R.1 + R.2) * Fp2.i + (R.1 - R.2)) ((R.1 + R.2) + Fp2.i * (R.1 - R.2)) =
      c2 Fp2.i t := by
  obtain ⟨hZ, hX⟩ := hR
  have hi' := hi (p := p)
  set i : Fp2 p := Fp2.i
  set Z := R.2
  have hi0 : i ≠ 0 := by
    intro h; rw [h] at hi'; norm_num at hi'
  have h16 : (16 : Fp2 p) ≠ 0 := by
    rw [show (16 : Fp2 p) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  have hk : -(16 * i * Z ^ 4) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h16 hi0) (pow_ne_zero 4 hZ))
  have hS : ((t * Z + Z) * i + (t * Z - Z)) ^ 4 + ((t * Z + Z) + i * (t * Z - Z)) ^ 4 =
      -8 * Z ^ 4 * (t ^ 4 - 6 * t ^ 2 + 1) := by
    linear_combination (2 * Z ^ 4 * (i ^ 2 * t ^ 4 + 6 * i ^ 2 * t ^ 2 + i ^ 2 + 4 * i * t ^ 4 -
      4 * i + 5 * t ^ 4 - 18 * t ^ 2 + 5)) * hi'
  have hD : ((t * Z + Z) * i + (t * Z - Z)) ^ 4 - ((t * Z + Z) + i * (t * Z - Z)) ^ 4 =
      2 * t * (t ^ 2 - 1) * -(16 * i * Z ^ 4) := by
    linear_combination (8 * Z ^ 4 * t * (i ^ 2 * t ^ 2 + i ^ 2 + 2 * i * t ^ 2 - 2 * i -
      t ^ 2 - 1)) * hi'
  have hN : -2 * (-8 * Z ^ 4 * (t ^ 4 - 6 * t ^ 2 + 1)) =
      i * (t ^ 4 - 6 * t ^ 2 + 1) * -(16 * i * Z ^ 4) := by
    linear_combination (16 * Z ^ 4 * (t ^ 4 - 6 * t ^ 2 + 1)) * hi'
  rw [coeffOf4_eq, hX, hS, hD, hN, c2, mul_div_mul_right _ _ hk]

theorem mem_six {R : XOnly.KPt p} {t : Fp2 p} (hR : Rep R t) (c : Fp2 p) :
    c ∈ six R ↔ c = c0 t ∨ c = c1 t ∨ c = c2 Fp2.i t ∨ c = -c0 t ∨ c = -c1 t ∨
      c = -c2 Fp2.i t := by
  simp [six, cand0 hR, cand1 hR, cand2 hR]

/-- The candidates are exactly the Montgomery coefficients of the curves with the `j`-invariant
of `E_A`. -/
theorem mem_six_iff {A t : Fp2 p} {R : XOnly.KPt p} (hR : Rep R t) (ht : Ord A 2 t)
    (c : Fp2 p) : c ∈ six R ↔ c ^ 2 ≠ 4 ∧ jMont c = jMont A := by
  obtain ⟨hrel, -, ht0, ht1, ht2⟩ := ht.rel h2
  have hA := eq_c1_of_rel h2 ht0 ht2 hrel
  have h0 := c0_sq_ne h2 ht0 ht1 ht2
  have h1 := c1_sq_ne h2 ht0 ht1 ht2
  have h2' := c2_sq_ne hi h2 ht0 ht1 ht2
  rw [mem_six hR, hA]
  constructor
  · intro h
    have hc : c ^ 2 ≠ 4 := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | rwa [neg_sq]
    exact ⟨hc, (jMont_eq_iff hi h2 ht0 ht1 ht2 hc).mpr (by tauto)⟩
  · rintro ⟨hc, hj⟩
    have := (jMont_eq_iff hi h2 ht0 ht1 ht2 hc).mp hj
    tauto

/-! ### The specification of `normalise` -/

/-- `c` is the normalised Montgomery coefficient of `E_A` (Remark 4.1): a Montgomery
coefficient (`c² ≠ 4`) of a curve with the `j`-invariant of `E_A` or its Frobenius conjugate,
and the largest such coefficient for the order `keyLt`. -/
def IsNormalised (A c : Fp2 p) : Prop :=
  c ^ 2 ≠ 4 ∧ (jMont c = jMont A ∨ jMont c = Fp2.conj (jMont A)) ∧
    ∀ d, d ^ 2 ≠ 4 → (jMont d = jMont A ∨ jMont d = Fp2.conj (jMont A)) →
      Fp2.keyLt c d = false

/-- **`normalise` is `NormaliseMontgomery`.** Let `R` represent the abscissa of a point of
order 4 on `E_A` whose double is not `(0, 0)`. Then `normalise R` is the normalised Montgomery
coefficient of `E_A`. -/
theorem normalise_spec {A t : Fp2 p} {R : XOnly.KPt p} (hR : Rep R t) (ht : Ord A 2 t) :
    IsNormalised A (normalise R) := by
  unfold IsNormalised
  have hmem : normalise R ∈ six R ++ (six R).map Fp2.conj := by
    have := keyMax_mem (six R ++ (six R).map Fp2.conj) (coeffOf4 R.1 R.2)
    rw [← normalise_eq] at this
    rcases List.mem_cons.mp this with h | h
    · rw [h]; exact List.mem_append_left _ List.mem_cons_self
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · rcases List.mem_append.mp hmem with h | h
    · exact ((mem_six_iff hR ht _).mp h).1
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
      rw [← hce]; exact conj_sq_ne ((mem_six_iff hR ht _).mp hc).1
  · rcases List.mem_append.mp hmem with h | h
    · exact Or.inl ((mem_six_iff hR ht _).mp h).2
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
      rw [← hce, jMont_conj, ((mem_six_iff hR ht _).mp hc).2]; exact Or.inr rfl
  · intro c hc hj
    rw [normalise_eq]
    refine keyMax_max _ _ _ (List.mem_cons_of_mem _ (List.mem_append.mpr ?_))
    rcases hj with hj | hj
    · exact Or.inl ((mem_six_iff hR ht _).mpr ⟨hc, hj⟩)
    · refine Or.inr (List.mem_map.mpr ⟨Fp2.conj c, (mem_six_iff hR ht _).mpr
        ⟨conj_sq_ne hc, ?_⟩, conj_conj c⟩)
      rw [jMont_conj, hj, conj_conj]

/-- **The normalised coefficient depends only on the `j`-invariant, up to conjugation.** -/
theorem normalise_eq_of_jMont {A A' t t' : Fp2 p} {R R' : XOnly.KPt p} (hR : Rep R t)
    (ht : Ord A 2 t) (hR' : Rep R' t') (ht' : Ord A' 2 t')
    (hj : jMont A' = jMont A ∨ jMont A' = Fp2.conj (jMont A)) : normalise R' = normalise R := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hc, hjR, hmax⟩ := normalise_spec hR ht
  obtain ⟨hc', hjR', hmax'⟩ := normalise_spec hR' ht'
  refine eq_of_keyLt_eq_false (hmax' _ hc ?_) (hmax _ hc' ?_)
  · rcases hj with hj | hj <;> rcases hjR with h | h <;> rw [h, hj] <;>
      simp only [conj_conj, true_or, or_true]
  · rcases hj with hj | hj <;> rcases hjR' with h | h <;> rw [h, hj] <;>
      simp only [conj_conj, true_or, or_true]

/-- **`normalise` is idempotent.** Recomputing the normalised coefficient from any point of
order 4 of the curve `E_c`, `c = normalise R`, gives `c` again. -/
theorem normalise_canonical {A t t' : Fp2 p} {R R' : XOnly.KPt p} (hR : Rep R t)
    (ht : Ord A 2 t) (hR' : Rep R' t') (ht' : Ord (normalise R) 2 t') :
    normalise R' = normalise R :=
  normalise_eq_of_jMont hR ht hR' ht' (normalise_spec hR ht).2.1

/-! ### KeyGen and the canonical-key check of SharedSecret -/

section Mike
variable {pr : Prm} [Fact pr.p.Prime] [Fact (¬ IsSquare (-1 : ZMod pr.p))]

/-- **The public key is the normalised coefficient of the codomain of the chain.** Whenever
`setup` succeeds, for even `e ≥ 2` and odd `x`, let `E_{A'}` be the codomain of the reference
chain of `e/2` four-isogenies on `K = P₀ + [x]Q₀`. Then `publicKey pr S x` is the largest
Montgomery coefficient of a curve whose `j`-invariant is that of `E_{A'}` or its conjugate. -/
theorem publicKey_normalised {S : Setup pr.p} (h : setup pr = some S) (he : pr.e % 2 = 0)
    (he2 : 2 ≤ pr.e) {x : ℕ} (hx : Odd x) :
    IsNormalised (chain (pr.e / 2) (S.A0, ((Impl.Curve.montgomery S.A0).add S.P0
      ((Impl.Curve.montgomery S.A0).smul x S.Q0)).x)).1 (publicKey pr S x) := by
  obtain ⟨-, hord, -, R, hR, hpk⟩ := publicKey_spec h he he2 hx
  rw [hpk]
  exact normalise_spec hR hord

/-- **KeyGen computes the normalised coefficient of `E_{M,0}/⟨[4]K⟩`.** Whenever `setup`
succeeds, for even `e ≥ 2` and odd `x`, let `K` be the point `P₀ + [x]Q₀` of `E_{M,0}(𝔽_{p²})`,
of order `2^(e+2)`. Then there is a group homomorphism `Ψ : E_{M,0}(𝔽_{p²}) →+ E_{A'}(𝔽_{p²})` onto
an elliptic curve `E_{A'}`, whose kernel is exactly `⟨[4]K⟩`, and `publicKey pr S x` is the
normalised Montgomery coefficient of `E_{A'}` (Remark 4.1). -/
theorem publicKey_isogeny {S : Setup pr.p} (h : setup pr = some S) (he : pr.e % 2 = 0)
    (he2 : 2 ≤ pr.e) {x : ℕ} (hx : Odd x) :
    ∃ (K : (toW (Impl.Curve.montgomery S.A0)).toAffine.Point) (A' : Fp2 pr.p)
      (Ψ : (toW (Impl.Curve.montgomery S.A0)).toAffine.Point →+ (Mont A').toAffine.Point),
      ofPoint K = (Impl.Curve.montgomery S.A0).add S.P0
        ((Impl.Curve.montgomery S.A0).smul x S.Q0) ∧
      addOrderOf K = 2 ^ (pr.e + 2) ∧
      Ψ.ker = AddSubgroup.zmultiples ((4 : ℕ) • K) ∧
      (Mont A').IsElliptic ∧ IsNormalised A' (publicKey pr S x) := by
  have h2 : (2 : Fp2 pr.p) ≠ 0 := Torsion.two_ne_zero
  obtain ⟨K, hK, ho, hne⟩ := Torsion.keyGen_kernel_spec h x
  obtain ⟨x', y', h', rfl, hord⟩ :=
    ord_of_addOrderOf (A := S.A0) h2 (pr.e + 1) K ho (fun y hy heq => by
      have hy0 : y = 0 := by
        have := (W_equation _ _ _ _).mp hy.1
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [this]; ring)
      subst hy0
      exact hne hx (congrArg (ofPoint (E := Impl.Curve.montgomery S.A0)) heq))
  have hx₀ : ((Impl.Curve.montgomery S.A0).add S.P0
      ((Impl.Curve.montgomery S.A0).smul x S.Q0)).x = x' := by
    rw [← hK]; rfl
  obtain ⟨k, hk⟩ : ∃ k, pr.e = 2 * k := ⟨pr.e / 2, by omega⟩
  have hk' : pr.e / 2 = k := by omega
  have hord' : Ord S.A0 (2 * k + 2) x' := by rw [← hk]; exact hord
  obtain ⟨Ψ, hker, -⟩ := chain_hom h2 (i := Fp2.i) (by rw [sq]; exact Fp2.i_mul_i) k h' hord'
  obtain ⟨-, -, hell, -⟩ := publicKey_spec h he he2 hx
  have hn := publicKey_normalised h he he2 hx
  rw [hx₀, hk'] at hn hell
  exact ⟨_, _, Ψ, hK, ho, hker, hell, hn⟩

/-- The coefficient recomputed by `sharedCodomain` from the 4-torsion point `[2]P₈` of a curve
`E_A` whose coefficient is normalised is `A` itself. -/
theorem kernelData_canonical {A A₀ t : Fp2 pr.p} {R : XOnly.KPt pr.p} (hR : Rep R t)
    (ht : Ord A₀ 2 t) (hA : A = normalise R) (he3 : 3 ≤ pr.e) {y : ℕ} {kd : KernelData pr.p}
    (hk : kernelData pr (Impl.Curve.montgomery A) y = some kd) :
    normalise (((Impl.Curve.montgomery A).dbl kd.sch.1).x, 1) = A := by
  have hA4 : A ^ 2 ≠ 4 := by rw [hA]; exact (normalise_spec hR ht).1
  obtain ⟨P, Q, hb, hsch, -, -, -, hP8, -, -, -⟩ := Torsion.kernelData_spec hA4 he3 hk
  rw [hsch]
  simp only
  rw [← ofPoint_dbl]
  have hT4 : addOrderOf ((2 ^ 1) • (2 ^ (pr.e - 1)) • P) = 2 ^ (1 + 1) :=
    Torsion.addOrderOf_two_pow_smul (k := 1) (n := 3) hP8 (by norm_num)
  have hTP : (2 ^ 1) • (2 ^ 1) • (2 ^ (pr.e - 1)) • P = (2 ^ (pr.e + 1)) • P := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    rw [show pr.e + 1 = pr.e - 1 + 2 by omega, pow_add]; ring
  have hne : ∀ y' (hy : (Mont A).toAffine.Nonsingular 0 y'),
      (2 ^ 1) • (2 ^ 1) • (2 ^ (pr.e - 1)) • P ≠ Point.some 0 y' hy := by
    intro y' hy heq
    have hy0 : y' = 0 := by
      have := (W_equation _ _ _ _).mp hy.1
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [this]; ring)
    subst hy0
    have hab := hb.above
    rw [show pr.e + 2 - 1 = pr.e + 1 by omega] at hab
    have hPQ : (2 ^ (pr.e + 1)) • P = (2 ^ (pr.e + 1)) • Q :=
      ofPoint_injective ((congrArg (ofPoint (E := Impl.Curve.montgomery A))
        (hTP.symm.trans heq)).trans hab.symm)
    have h0 : (2 ^ (pr.e + 1)) • (P + 1 • Q) = 0 := by
      rw [one_nsmul, nsmul_add, hPQ, ← add_nsmul,
        show 2 ^ (pr.e + 1) + 2 ^ (pr.e + 1) = 2 ^ (pr.e + 2) by ring, ← hb.orderQ]
      exact addOrderOf_nsmul_eq_zero Q
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hb.addOrderOf_add_nsmul 1] at hdvd
    have := Nat.le_of_dvd (by positivity) hdvd
    have : 2 ^ (pr.e + 1) < 2 ^ (pr.e + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨x', y', h', hTe, hord'⟩ := ord_of_addOrderOf (A := A) h2 1 _ hT4 hne
  rw [pow_one] at hTe
  rw [hTe]
  have hR' : Rep ((x', 1) : XOnly.KPt pr.p) x' := ⟨one_ne_zero, (mul_one _).symm⟩
  have hord'' : Ord (normalise R) 2 x' := hA ▸ hord'
  show normalise (x', 1) = A
  exact (normalise_canonical hR ht hR' hord'').trans hA.symm

/-- **Honest public keys pass the canonical-key check.** Let `A = publicKey pr S x` be an honest
public key. Whenever `kernelData` succeeds on `E_A` (for any scalar `y`), the coefficient
recomputed by `sharedCodomain` from the 4-torsion point `[2]P₈` is `A` itself, so the check
`normalise ((E.dbl kd.sch.1).x, 1) ≠ A` does not reject the key. -/
theorem canonical_check {S : Setup pr.p} (h : setup pr = some S) (he : pr.e % 2 = 0)
    (he3 : 3 ≤ pr.e) {x : ℕ} (hx : Odd x) {y : ℕ} {kd : KernelData pr.p}
    (hk : kernelData pr (Impl.Curve.montgomery (publicKey pr S x)) y = some kd) :
    normalise (((Impl.Curve.montgomery (publicKey pr S x)).dbl kd.sch.1).x, 1) =
      publicKey pr S x := by
  obtain ⟨-, hord, -, R, hR, hpk⟩ := publicKey_spec h he (by omega) hx
  exact kernelData_canonical hR hord hpk he3 hk

end Mike

end MikeVerification.Refine.Normalise
