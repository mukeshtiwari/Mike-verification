import MikeVerification.Impl.Mike
import MikeVerification.Refine.Invariants
import MikeVerification.Spec.Protocol
import MikeVerification.Math.ThetaChange
import MikeVerification.Refine.Normalise

/-!
# Refinement: correctness of the executable MIKE

The executable protocol `Impl.Mike.{keyGen, sharedSecret}` is an instance of the abstract
`Spec.InvNIKE` (`nike`, `nike_shared`). Its correctness, `mike_correct`, is derived from:

* the proved refinement `Refine.Invariants.absoluteInvariants_congr_of_J` (the hashed
  invariants computed by `Impl` are `J_MIKE` normalised by `I₀`, so they agree as soon as `I₀`
  and the power sums `J_n` rescale consistently);
* the proved `sharedCodomain_isSym`: computed theta null points are `[i]`-symmetric
  (Lemma H.5(1));
* the proved `Math.Invariants.imike_of_thetaChange` (Lemma H.1 and a reindexing): under a change
  of `[i]`-adapted theta structure `b ∘ π = λ ε b'`, `I₀` and the power sums `J_n` rescale by
  `λ²` and `λ^{2n}`, for any injective `π` fixing `0` and without any nonvanishing condition.
  (The paper's sharper conclusion, `σ ∈ S_MIKE` by Proposition H.2, is `thm42`; it is not
  needed for correctness);
* the proved `sharedCodomain_isSome`: an honest public key decodes to itself
  (`decodePk?_encodePk`), passes the canonical-key check (`Refine.Normalise.canonical_check`)
  and the gluing returns the two chain-kernel images, so SharedSecret produces a codomain as
  soon as the two run-time conditions `notFp` and `basis` below hold;
* the hypotheses bundled in `MikeModel` — results of the paper that are **not** proved here
  and are passed explicitly instead of being postulated as axioms (see `Trusted/Axioms.lean`):
  - `notFp`, `basis`: the public key of an honest secret key (`ValidSk`: `x ≡ 3 mod 8`,
    `x < 2^e`) is not in `𝔽_p`, and the torsion-basis search succeeds on its curve (the two
    conditions under which the implementation may still reject an honest key);
  - `commute`: the codomains computed by honest parties are isomorphic (module-action
    commutativity, Theorem 2.3 / §4.2, and Theorem 4.1 for the gluing);
  - `thetaChange`: Lemmas H.2–H.3 with the theta transformation formula: the `[i]`-adapted
    null points of isomorphic fourfolds differ by an index permutation fixing `0`, signs and a
    scalar (weaker than the paper's `GL₄(𝔽₂)` form, `thetaChange_of_linear`);
  - `weilQuadrics`: Lemma H.5(2) for honestly computed null points.

  Earlier versions also assumed that the `[i]`-even adapted coordinates of computed null points
  are nonzero (genericity). That hypothesis is gone: it is needed for the `S_MIKE` form of
  Theorem 4.2, not for the hashed invariants to agree.

The set of honest keys is **not** a parameter of the model: it is the concrete predicate
`ValidSk`, which is exactly the image of the sampling map `skOfBytes` (`skOfBytes_valid`,
`validSk_iff`). So a `MikeModel` cannot be inhabited vacuously by declaring every key
invalid: `notFp`, `basis` and `commute` constrain every pair of keys that KeyGen can output
(`mike_correct_bytes`).

`mike_correct` is stated for the data returned by `setup` and for even `e` (all six parameter
sets), which is what `canonical_check` needs.

Primality of `p` is a type-class argument here; for the six concrete parameter sets it is proved
in `Refine/Primes.lean`.

`mike_hashed_correct` lifts this to `MIKE.SharedKey` of §4.4.
-/

namespace MikeVerification.Refine.Protocol
open Impl Impl.Mike Impl.Theta Math.Invariants Refine.Invariants

variable (pr : Prm) (S : Setup pr.p)

/-- Executable MIKE as an invariant-keyed NIKE. -/
def nike : Spec.InvNIKE ℕ ByteArray (Struct4 (ZMod pr.p)) ByteArray where
  keyGen x := (keyGen pr S x).1
  sharedObj x pk := (decodePk? pr pk).bind (sharedCodomain pr x)
  key T := hashInvariants pr (absoluteInvariants T)

theorem nike_shared (x : ℕ) (pk : ByteArray) :
    (nike pr S).shared x pk = sharedSecret pr x pk := by
  simp only [Spec.InvNIKE.shared, nike, sharedSecret, Option.map_bind]
  rfl

/-! ### Honest secret keys -/

/-- **Honest secret keys** (Algorithm 1, line 1): scalars `x ≡ 3 mod 8` with `x < 2^e`.
This is exactly the image of the sampling map `skOfBytes` (`validSk_iff`). -/
def ValidSk (x : ℕ) : Prop := x % 8 = 3 ∧ x < 2 ^ pr.e

instance (x : ℕ) : Decidable (ValidSk pr x) := by unfold ValidSk; infer_instance

variable {pr} in
/-- Every secret key produced by the sampling map is honest. -/
theorem skOfBytes_valid (he : 3 ≤ pr.e) (b : ByteArray) : ValidSk pr (skOfBytes pr b) := by
  refine ⟨?_, Nat.mod_lt _ (by positivity)⟩
  obtain ⟨k, hk⟩ : ∃ k, pr.e = k + 3 := ⟨pr.e - 3, by omega⟩
  have h8 : 8 ∣ 2 ^ pr.e := ⟨2 ^ k, by rw [hk, pow_add]; ring⟩
  rw [skOfBytes, Nat.mod_mod_of_dvd _ h8]
  omega

private theorem toList_loop (bs : ByteArray) : ∀ (k i : ℕ) (r : List UInt8), bs.size - i = k →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  have hsz : bs.size = bs.data.toList.length := by
    rw [Array.length_toList]; rfl
  intro k
  induction k with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop]
    have hi : ¬ i < bs.size := by omega
    have h2 : bs.data.toList.length ≤ i := by omega
    simp only [hi, ↓reduceIte, List.drop_eq_nil_of_le h2, List.append_nil]
  | succ k ih =>
    intro i r h
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    have hi' : i < bs.data.toList.length := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i + 1) _ (by omega), List.drop_eq_getElem_cons hi']
    have hg : bs.get! i = bs.data.toList[i] := by
      cases bs with
      | mk d =>
        show d[i]! = _
        rw [getElem!_pos d i (by simpa using hi')]; simp
    rw [hg, List.reverse_cons, List.append_assoc]; rfl

/-- `ByteArray.toList` lists the underlying array. -/
theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  have := toList_loop bs _ 0 [] rfl
  simpa [ByteArray.toList] using this

/-- Decoding inverts encoding, up to truncation to `len` bytes. -/
theorem bytesToNat_natToBytes (n len : ℕ) : bytesToNat (natToBytes n len) = n % 256 ^ len := by
  have key : ∀ (len j : ℕ), ((List.range' j len).map fun k => (n / 256 ^ k % 256).toUInt8).foldr
      (fun x acc => x.toNat + 256 * acc) 0 = n / 256 ^ j % 256 ^ len := by
    intro len
    induction len with
    | zero => intro j; simp [Nat.mod_one]
    | succ len ih =>
      intro j
      rw [List.range'_succ, List.map_cons, List.foldr_cons, ih (j + 1)]
      have h1 : (n / 256 ^ j % 256).toUInt8.toNat = n / 256 ^ j % 256 := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd]
      rw [h1, pow_succ, ← Nat.div_div_eq_div_mul, pow_succ', Nat.mod_mul]
  have := key len 0
  simpa [bytesToNat, natToBytes, byteArray_toList, List.range_eq_range'] using this

variable {pr} in
/-- Conversely every honest key is produced by the sampling map, from its own encoding. -/
theorem skOfBytes_encodeSk {x : ℕ} (hx : ValidSk pr x) : skOfBytes pr (encodeSk pr x) = x := by
  obtain ⟨h8, hlt⟩ := hx
  have hle : 2 ^ pr.e ≤ 256 ^ ((pr.e + 7) / 8) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [skOfBytes, encodeSk, bytesToNat_natToBytes, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle)]
  have : x / 8 * 8 + 3 = x := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

variable {pr} in
/-- `ValidSk` is exactly the image of the secret-key sampling map of Algorithm 1. -/
theorem validSk_iff (he : 3 ≤ pr.e) (x : ℕ) : ValidSk pr x ↔ ∃ b, skOfBytes pr b = x :=
  ⟨fun hx => ⟨_, skOfBytes_encodeSk hx⟩, fun ⟨b, hb⟩ => hb ▸ skOfBytes_valid he b⟩

/-! ### Honest public keys are accepted -/

section Accept
variable {pr} {S}

theorem size_natToBytes (n len : ℕ) : (natToBytes n len).size = len := by
  simp [natToBytes, ByteArray.size]

theorem p_lt_encLen : pr.p < 256 ^ pr.encLen := by
  have h1 : pr.p < 2 ^ (pr.p.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (pr.p.log2 + 1) ≤ 256 ^ pr.encLen := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold Prm.encLen; omega)
  omega

/-- **Public keys decode to what was encoded.** -/
theorem decodePk?_encodePk [NeZero pr.p] (A : Fp2 pr.p) : decodePk? pr (encodePk pr A) = some A := by
  have hre : A.re.val < pr.p := ZMod.val_lt _
  have him : A.im.val < pr.p := ZMod.val_lt _
  have hL := p_lt_encLen (pr := pr)
  have e0 : (encodePk pr A).extract 0 pr.encLen = natToBytes A.re.val pr.encLen :=
    ByteArray.extract_append_eq_left (size_natToBytes _ _).symm
  have e1 : (encodePk pr A).extract pr.encLen (2 * pr.encLen) = natToBytes A.im.val pr.encLen :=
    ByteArray.extract_append_eq_right (size_natToBytes _ _).symm
      (by rw [size_natToBytes, size_natToBytes]; ring)
  have hsz : (encodePk pr A).size = 2 * pr.encLen := by
    rw [encodePk, ByteArray.size_append, size_natToBytes, size_natToBytes]; ring
  rw [decodePk?, e0, e1, bytesToNat_natToBytes, bytesToNat_natToBytes,
    Nat.mod_eq_of_lt (lt_trans hre hL), Nat.mod_eq_of_lt (lt_trans him hL)]
  simp [hsz, hre, him]

/-- The gluing returns one image per chain-kernel point. -/
theorem gluingIsogeny_length (E : Curve (Fp2 pr.p)) (sch diag : Pt (Fp2 pr.p) × Pt (Fp2 pr.p))
    (glue chain : List (Pt (Fp2 pr.p) × Pt (Fp2 pr.p))) :
    (Gluing.gluingIsogeny E sch diag glue chain).2.length = chain.length := by
  simp [Gluing.gluingIsogeny, Gluing.dimFourGluing, Gluing.diagonalIsogeny, Gluing.scholtenIsogeny]


/-- `kernelData` succeeds exactly when the torsion-basis search does, and its chain kernel has
two points. -/
theorem kernelData_of_torsionBasis {E : Curve (Fp2 pr.p)} {x : ℕ} {P Q : Pt (Fp2 pr.p)}
    (h : E.torsionBasis (pr.e + 2) = some (P, Q)) :
    ∃ kd, kernelData pr E x = some kd ∧ kd.chain.length = 2 :=
  ⟨_, by simp [kernelData, h]; rfl, rfl⟩

/-- **Honest public keys are accepted.** If `setup` succeeded, `e` is even and the public key
`A` of an honest secret key is not in `𝔽_p` and the torsion-basis search succeeds on `E_A`,
then `sharedCodomain` returns a codomain: the canonical-key check passes (`canonical_check`) and
the gluing returns the two chain-kernel images. -/
theorem sharedCodomain_isSome [Fact pr.p.Prime] [Fact (¬ IsSquare (-1 : ZMod pr.p))]
    (hS : setup pr = some S) (he : pr.e % 2 = 0) (he3 : 3 ≤ pr.e) {x y : ℕ} (hy : ValidSk pr y)
    (hFp : (publicKey pr S y).isFp = false)
    (hB : ((Curve.montgomery (publicKey pr S y)).torsionBasis (pr.e + 2)).isSome) :
    (sharedCodomain pr x (publicKey pr S y)).isSome := by
  obtain ⟨⟨P, Q⟩, hPQ⟩ := Option.isSome_iff_exists.mp hB
  obtain ⟨kd, hk, hlen⟩ := kernelData_of_torsionBasis (x := x) hPQ
  have hodd : Odd y := Nat.odd_iff.mpr (by have := hy.1; omega)
  have hcan := Refine.Normalise.canonical_check hS he he3 hodd hk
  obtain ⟨T3, T4, hT⟩ : ∃ T3 T4, (Gluing.gluingIsogeny (Curve.montgomery (publicKey pr S y))
      kd.sch kd.diag kd.glue kd.chain).2 = [T3, T4] :=
    List.length_eq_two.mp (by rw [gluingIsogeny_length, hlen])
  simp [sharedCodomain, hFp, hk, hcan, hT]

end Accept

/-- The mathematical facts the correctness of MIKE rests on, as hypotheses.

There is deliberately no field for "which keys are honest": the hypotheses quantify over the
concrete set `ValidSk pr`, the image of `skOfBytes`. `Iso` stays abstract, but `commute` must
exhibit, for every pair of honest keys, two *computed* codomains related by it. -/
structure MikeModel [Fact pr.p.Prime] where
  /-- Isomorphism of the abelian fourfolds underlying two theta structures. -/
  Iso : Struct4 (ZMod pr.p) → Struct4 (ZMod pr.p) → Prop
  /-- Genericity (Algorithm 2, line 2 and Remark F.1): the public key of an honest secret key
  is not in `𝔽_p`. -/
  notFp : ∀ x, ValidSk pr x → (publicKey pr S x).isFp = false
  /-- The torsion-basis search of SharedSecret (a bounded search for a point of full even order,
  `Impl.Curve.torsionBasis`) succeeds on the curve of an honest public key. -/
  basis : ∀ x, ValidSk pr x →
    ((Curve.montgomery (publicKey pr S x)).torsionBasis (pr.e + 2)).isSome
  /-- Commutativity of the module action: the codomains computed by honest parties are
  isomorphic (Theorem 2.3 / §4.2, and Theorem 4.1 for the gluing). That they *are* computed is
  proved (`sharedCodomain_isSome`) from `notFp` and `basis`. -/
  commute : ∀ x y X Y, ValidSk pr x → ValidSk pr y →
    sharedCodomain pr x (publicKey pr S y) = some X →
    sharedCodomain pr y (publicKey pr S x) = some Y → Iso X Y
  /-- Lemmas H.2, H.3 and the theta transformation formula ([Dar25b, Thm 6.2.10], [Rob23,
  App. B.1]): the `[i]`-adapted theta null points `b = adapted (nullFn X)`,
  `b' = adapted (nullFn Y)` of isomorphic fourfolds with `𝔽_p`-rational `[i]`-adapted theta
  structures satisfy `b (π i) = λ ε_i b' i`, for an index permutation `π` fixing `0`, signs
  `ε_i = ±1` and a scalar `λ`. The paper gives this with `π` the permutation of a matrix in
  `GL₄(𝔽₂)`, which is stronger (`thetaChange_of_linear`); linearity is not needed. -/
  thetaChange : ∀ X Y, Iso X Y → ∃ (π : Fin 16 → Fin 16) (ε : Fin 16 → ZMod pr.p)
    (l : (ZMod pr.p)ˣ), Function.Injective π ∧ π 0 = 0 ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i, adapted (nullFn X) (π i) = l * ε i * adapted (nullFn Y) i
  /-- Lemma H.5(2) for honestly computed codomains. -/
  weilQuadrics : ∀ x y X, ValidSk pr x → ValidSk pr y →
    sharedCodomain pr x (publicKey pr S y) = some X → WeilQuadrics (nullFn X)

variable {pr S}

/-- **Lemma H.5(1) for the implementation.** When the dimension-4 chain has at least one step
(`e ≥ 4`; all parameter sets have `e ≥ 228`), the computed theta null point is
`[i]`-symmetric. -/
theorem sharedCodomain_isSym (he : 4 ≤ pr.e) {x : ℕ} {A : Fp2 pr.p} {X : Struct4 (ZMod pr.p)}
    (h : sharedCodomain pr x A = some X) : Refine.Theta.IsSym X.null := by
  obtain ⟨n, hn⟩ : ∃ n, pr.e - 3 = n + 1 := ⟨pr.e - 4, by omega⟩
  by_cases hA : A.isFp = true
  · simp [sharedCodomain, hA] at h
  · rcases hk : kernelData pr (Curve.montgomery A) x with _ | kd
    · simp [sharedCodomain, hA, hk] at h
    · rcases hg : Gluing.gluingIsogeny (Curve.montgomery A) kd.sch kd.diag kd.glue kd.chain
        with ⟨S, T⟩
      rcases T with _ | ⟨T3, _ | ⟨T4, _ | ⟨T5, rest⟩⟩⟩ <;> simp [sharedCodomain, hA, hk, hg] at h
      rw [← h.2, hn]
      exact Refine.Theta.isogenyChain_isSym _ _ _

/-- The theta transformation formula in the form of the paper (Lemmas H.2–H.3: the index
permutation of a matrix `U ∈ GL₄(𝔽₂)`) implies the form assumed by `MikeModel.thetaChange`. -/
theorem thetaChange_of_linear {F : Type*} [CommRing F] {a a' : Fin 16 → F} {u : Fin 4 → Fin 16}
    (hinj : Function.Injective (linOf u)) {ε : Fin 16 → F} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {l : Fˣ} (h : ∀ i, adapted a (linOf u i) = l * ε i * adapted a' i) :
    ∃ (π : Fin 16 → Fin 16) (ε : Fin 16 → F) (l : Fˣ), Function.Injective π ∧ π 0 = 0 ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, adapted a (π i) = l * ε i * adapted a' i :=
  ⟨linOf u, ε, l, hinj, linOf_zero u, hε, h⟩

/-- **Theorem 4.2 (⇒)** in the form of the paper (`I = u · σ(I')` with `σ ∈ S_MIKE`), from the
paper's form of the theta transformation formula and the genericity condition that the
`[i]`-even adapted coordinates are nonzero (Lemma H.1 and Proposition H.2). The correctness
theorem does not use it: it needs neither linearity nor nonvanishing
(`Math.Invariants.imike_of_thetaChange`). -/
theorem thm42 {F : Type*} [Field F] {a a' : Fin 16 → F} (ha : Sym a) (ha' : Sym a')
    (hnz : ∀ j ∉ oddList, adapted a j ≠ 0) {u : Fin 4 → Fin 16}
    (hinj : Function.Injective (linOf u)) {ε : Fin 16 → F} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (l : Fˣ) (h : ∀ i, adapted a (linOf u i) = l * ε i * adapted a' i) :
    ∃ σ ∈ SMIKE, ∃ c : Fˣ, IMIKE a' = fun i => (c : F) * act σ (IMIKE a) i := by
  obtain ⟨σ, hσ, hI⟩ := thm42_of_thetaChange ha ha' hnz ⟨u, rfl⟩ hinj hε l h
  exact ⟨σ, hσ, l⁻¹ ^ 2, by rw [Units.val_pow_eq_pow_val]; exact hI⟩

/-- An honest party decodes the other party's public key to that party's `publicKey`. -/
theorem decodePk?_keyGen [Fact pr.p.Prime] (y : ℕ) :
    decodePk? pr (keyGen pr S y).1 = some (publicKey pr S y) :=
  have : NeZero pr.p := ⟨(Fact.out : pr.p.Prime).ne_zero⟩
  decodePk?_encodePk _

/-- **Correctness of MIKE** (the executable `SharedSecret`, Algorithm 2): two honest parties
obtain the same, non-`⊥`, shared secret, for the data returned by `setup` and even `e`. -/
theorem mike_correct [Fact pr.p.Prime] [Fact (¬ IsSquare (-1 : ZMod pr.p))]
    (M : MikeModel pr S) (hS : setup pr = some S) (he : 4 ≤ pr.e) (he2 : pr.e % 2 = 0)
    {x y : ℕ} (hx : ValidSk pr x) (hy : ValidSk pr y) :
    sharedSecret pr x (keyGen pr S y).1 = sharedSecret pr y (keyGen pr S x).1 ∧
      (sharedSecret pr x (keyGen pr S y).1).isSome := by
  have hobj : ∀ a b, (nike pr S).sharedObj a ((nike pr S).keyGen b) =
      sharedCodomain pr a (publicKey pr S b) := fun a b => by
    show (decodePk? pr (keyGen pr S b).1).bind (sharedCodomain pr a) = _
    rw [decodePk?_keyGen]; rfl
  -- facts about every computed codomain
  let Good : Struct4 (ZMod pr.p) → Prop := fun X => NullRel (nullFn X)
  have good : ∀ a b X, ValidSk pr a → ValidSk pr b →
      sharedCodomain pr a (publicKey pr S b) = some X → Good X :=
    fun a b X ha hb h => ⟨isSym_sym (sharedCodomain_isSym he h), M.weilQuadrics a b X ha hb h⟩
  have hsome : ∀ a b, ValidSk pr b → ∃ X, sharedCodomain pr a (publicKey pr S b) = some X :=
    fun a b hb => Option.isSome_iff_exists.mp
      (sharedCodomain_isSome hS he2 (by omega) hb (M.notFp b hb) (M.basis b hb))
  let Iso' : Struct4 (ZMod pr.p) → Struct4 (ZMod pr.p) → Prop := fun X Y =>
    M.Iso X Y ∧ Good X ∧ Good Y
  have H : (nike pr S).Hyp Iso' (ValidSk pr) :=
    { commute := fun a b ha hb => by
        obtain ⟨X, hX⟩ := hsome a b hb
        obtain ⟨Y, hY⟩ := hsome b a ha
        exact ⟨X, Y, (hobj a b).trans hX, (hobj b a).trans hY, M.commute a b X Y ha hb hX hY,
          good a b X ha hb hX, good b a Y hb ha hY⟩
      key_iso := fun X Y ⟨hXY, hX, hY⟩ => by
        obtain ⟨π, ε, l, hinj, hπ0, hε, h⟩ := M.thetaChange X Y hXY
        obtain ⟨h0, hJ⟩ := imike_of_thetaChange hX.toSym hY.toSym hinj hπ0 hε (l : ZMod pr.p) h
        show hashInvariants pr (absoluteInvariants X) = hashInvariants pr (absoluteInvariants Y)
        rw [absoluteInvariants_congr_of_J hX hY (pow_ne_zero 2 l.ne_zero) h0 hJ] }
  simp only [← nike_shared (S := S)]
  exact (nike pr S).correct H hx hy

/-- **Correctness of MIKE on sampled keys**: for *any* two byte strings fed to the secret-key
sampling map of Algorithm 1, the two parties obtain the same, non-`⊥`, shared secret. No
validity hypothesis is left. -/
theorem mike_correct_bytes [Fact pr.p.Prime] [Fact (¬ IsSquare (-1 : ZMod pr.p))]
    (M : MikeModel pr S) (hS : setup pr = some S) (he : 4 ≤ pr.e) (he2 : pr.e % 2 = 0)
    (a b : ByteArray) :
    sharedSecret pr (skOfBytes pr a) (keyGen pr S (skOfBytes pr b)).1 =
        sharedSecret pr (skOfBytes pr b) (keyGen pr S (skOfBytes pr a)).1 ∧
      (sharedSecret pr (skOfBytes pr a) (keyGen pr S (skOfBytes pr b)).1).isSome :=
  mike_correct M hS he he2 (skOfBytes_valid (by omega) a) (skOfBytes_valid (by omega) b)

/-- **Correctness of the hashed NIKE** `MIKE.SharedKey` (§4.4), for any KDF. -/
theorem mike_hashed_correct [Fact pr.p.Prime] [Fact (¬ IsSquare (-1 : ZMod pr.p))]
    (M : MikeModel pr S) (hS : setup pr = some S) (he : 4 ≤ pr.e) (he2 : pr.e % 2 = 0)
    {ID Out : Type*} [LinearOrder ID] (KDF : ID → ID → ByteArray → ByteArray → ByteArray → Out)
    {x y : ℕ} (hx : ValidSk pr x) (hy : ValidSk pr y) (idA idB : ID) :
    Spec.hashedKey (sharedSecret pr) KDF idB (keyGen pr S y).1 idA (keyGen pr S x).1 x =
      Spec.hashedKey (sharedSecret pr) KDF idA (keyGen pr S x).1 idB (keyGen pr S y).1 y :=
  Spec.hashedKey_symm _ _ (mike_correct M hS he he2 hx hy).1

end MikeVerification.Refine.Protocol
