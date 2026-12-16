import MikeVerification.Impl.Mike
import MikeVerification.Refine.Invariants
import MikeVerification.Spec.Protocol
import MikeVerification.Math.ThetaChange

/-!
# Refinement: correctness of the executable MIKE

The executable protocol `Impl.Mike.{keyGen, sharedSecret}` is an instance of the abstract
`Spec.InvNIKE` (`nike`, `nike_shared`). Its correctness, `mike_correct`, is derived from:

* the proved refinement `Refine.Invariants.absoluteInvariants_congr` (the hashed invariants
  computed by `Impl` are `J_MIKE` normalised, hence invariant under `S_MIKE` and rescaling);
* the proved `sharedCodomain_isSym`: computed theta null points are `[i]`-symmetric
  (Lemma H.5(1));
* the proved `Math.Invariants.thm42_of_thetaChange` (Lemma H.1 and Proposition H.2): the
  invariants transform by `S_MIKE` under any change of `[i]`-adapted theta structure;
* the hypotheses bundled in `MikeModel` — results of the paper that are **not** proved here
  and are passed explicitly instead of being postulated as axioms (see `Trusted/Axioms.lean`):
  - `commute`: for honest secret keys (`ValidSk`: `x ≡ 3 mod 8`, `x < 2^e`), both parties'
    codomains exist and are isomorphic (module-action commutativity, Theorem 2.3 / §4.2, and
    Theorem 4.1 for the gluing);
  - `thetaChange`: Lemmas H.2–H.3 with the theta transformation formula: the `[i]`-adapted
    null points of isomorphic fourfolds differ by a `GL₄(𝔽₂)` index permutation, signs and a
    scalar;
  - `nonvanishing`: the `[i]`-even adapted coordinates of honestly computed null points are
    nonzero;
  - `weilQuadrics`: Lemma H.5(2) for honestly computed null points.

The set of honest keys is **not** a parameter of the model: it is the concrete predicate
`ValidSk`, which is exactly the image of the sampling map `skOfBytes` (`skOfBytes_valid`,
`validSk_iff`). So a `MikeModel` cannot be inhabited vacuously by declaring every key
invalid: `commute` has to produce codomains and an `Iso` between them for every pair of keys
that KeyGen can output (`mike_correct_bytes`).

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

/-- The mathematical facts the correctness of MIKE rests on, as hypotheses.

There is deliberately no field for "which keys are honest": the hypotheses quantify over the
concrete set `ValidSk pr`, the image of `skOfBytes`. `Iso` stays abstract, but `commute` must
exhibit, for every pair of honest keys, two *computed* codomains related by it. -/
structure MikeModel [Fact pr.p.Prime] where
  /-- Isomorphism of the abelian fourfolds underlying two theta structures. -/
  Iso : Struct4 (ZMod pr.p) → Struct4 (ZMod pr.p) → Prop
  /-- Commutativity of the module action: honest parties obtain isomorphic codomains. -/
  commute : ∀ x y, ValidSk pr x → ValidSk pr y → ∃ X Y,
    (decodePk? pr (keyGen pr S y).1).bind (sharedCodomain pr x) = some X ∧
    (decodePk? pr (keyGen pr S x).1).bind (sharedCodomain pr y) = some Y ∧ Iso X Y
  /-- Lemmas H.2, H.3 and the theta transformation formula ([Dar25b, Thm 6.2.10], [Rob23,
  App. B.1]): the `[i]`-adapted theta null points `b = adapted (nullFn X)`,
  `b' = adapted (nullFn Y)` of isomorphic fourfolds with `𝔽_p`-rational `[i]`-adapted theta
  structures satisfy `b (π i) = λ ε_i b' i`, for the index permutation `π` of a matrix in
  `GL₄(𝔽₂)`, signs `ε_i = ±1` and a scalar `λ`. -/
  thetaChange : ∀ X Y, Iso X Y → ∃ (u : Fin 4 → Fin 16) (ε : Fin 16 → ZMod pr.p)
    (l : (ZMod pr.p)ˣ), Function.Injective (linOf u) ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i, adapted (nullFn X) (linOf u i) = l * ε i * adapted (nullFn Y) i
  /-- Genericity: the ten `[i]`-even adapted coordinates of an honestly computed null point
  are nonzero (so that the invariants are defined, `I₀ ≠ 0`, and Proposition H.2 applies). -/
  nonvanishing : ∀ x y X, ValidSk pr x → ValidSk pr y →
    (decodePk? pr (keyGen pr S y).1).bind (sharedCodomain pr x) = some X →
    ∀ j ∉ oddList, adapted (nullFn X) j ≠ 0
  /-- Lemma H.5(2) for honestly computed codomains. -/
  weilQuadrics : ∀ x y X, ValidSk pr x → ValidSk pr y →
    (decodePk? pr (keyGen pr S y).1).bind (sharedCodomain pr x) = some X →
    WeilQuadrics (nullFn X)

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

/-- **Theorem 4.2 (⇒)**, derived from `thetaChange` by Lemma H.1 and Proposition H.2. -/
theorem MikeModel.thm42 [Fact pr.p.Prime] (M : MikeModel pr S) {X Y : Struct4 (ZMod pr.p)}
    (hXY : M.Iso X Y) (hX : Sym (nullFn X)) (hY : Sym (nullFn Y))
    (hnz : ∀ j ∉ oddList, adapted (nullFn X) j ≠ 0) :
    ∃ σ ∈ SMIKE, ∃ u : (ZMod pr.p)ˣ,
      IMIKE (nullFn Y) = fun i => (u : ZMod pr.p) * act σ (IMIKE (nullFn X)) i := by
  obtain ⟨u, ε, l, hinj, hε, h⟩ := M.thetaChange X Y hXY
  obtain ⟨σ, hσ, hI⟩ := thm42_of_thetaChange hX hY hnz ⟨u, rfl⟩ hinj hε l h
  exact ⟨σ, hσ, l⁻¹ ^ 2, by rw [Units.val_pow_eq_pow_val]; exact hI⟩

/-- **Correctness of MIKE** (the executable `SharedSecret`, Algorithm 2): two honest parties
obtain the same, non-`⊥`, shared secret. -/
theorem mike_correct [Fact pr.p.Prime] (M : MikeModel pr S) (he : 4 ≤ pr.e) {x y : ℕ}
    (hx : ValidSk pr x) (hy : ValidSk pr y) :
    sharedSecret pr x (keyGen pr S y).1 = sharedSecret pr y (keyGen pr S x).1 ∧
      (sharedSecret pr x (keyGen pr S y).1).isSome := by
  -- facts about every computed codomain
  let Good : Struct4 (ZMod pr.p) → Prop := fun X =>
    NullRel (nullFn X) ∧ ∀ j ∉ oddList, adapted (nullFn X) j ≠ 0
  have good : ∀ a b X, ValidSk pr a → ValidSk pr b →
      (decodePk? pr (keyGen pr S b).1).bind (sharedCodomain pr a) = some X → Good X :=
    fun a b X ha hb h => by
      obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨⟨isSym_sym (sharedCodomain_isSym he h'), M.weilQuadrics a b X ha hb h⟩,
        M.nonvanishing a b X ha hb h⟩
  let Iso' : Struct4 (ZMod pr.p) → Struct4 (ZMod pr.p) → Prop := fun X Y =>
    M.Iso X Y ∧ Good X ∧ Good Y
  have H : (nike pr S).Hyp Iso' (ValidSk pr) :=
    { commute := fun a b ha hb => by
        obtain ⟨X, Y, hX, hY, hXY⟩ := M.commute a b ha hb
        exact ⟨X, Y, hX, hY, hXY, good a b X ha hb hX, good b a Y hb ha hY⟩
      key_iso := fun X Y ⟨hXY, ⟨hX, hXnz⟩, ⟨hY, _⟩⟩ => by
        obtain ⟨σ, hσ, u, hI⟩ := M.thm42 hXY hX.toSym hY.toSym hXnz
        show hashInvariants pr (absoluteInvariants X) = hashInvariants pr (absoluteInvariants Y)
        rw [absoluteInvariants_congr hY hX hσ u hI] }
  simp only [← nike_shared (S := S)]
  exact (nike pr S).correct H hx hy

/-- **Correctness of MIKE on sampled keys**: for *any* two byte strings fed to the secret-key
sampling map of Algorithm 1, the two parties obtain the same, non-`⊥`, shared secret. No
validity hypothesis is left. -/
theorem mike_correct_bytes [Fact pr.p.Prime] (M : MikeModel pr S) (he : 4 ≤ pr.e)
    (a b : ByteArray) :
    sharedSecret pr (skOfBytes pr a) (keyGen pr S (skOfBytes pr b)).1 =
        sharedSecret pr (skOfBytes pr b) (keyGen pr S (skOfBytes pr a)).1 ∧
      (sharedSecret pr (skOfBytes pr a) (keyGen pr S (skOfBytes pr b)).1).isSome :=
  mike_correct M he (skOfBytes_valid (by omega) a) (skOfBytes_valid (by omega) b)

/-- **Correctness of the hashed NIKE** `MIKE.SharedKey` (§4.4), for any KDF. -/
theorem mike_hashed_correct [Fact pr.p.Prime] (M : MikeModel pr S) (he : 4 ≤ pr.e)
    {ID Out : Type*} [LinearOrder ID] (KDF : ID → ID → ByteArray → ByteArray → ByteArray → Out)
    {x y : ℕ} (hx : ValidSk pr x) (hy : ValidSk pr y) (idA idB : ID) :
    Spec.hashedKey (sharedSecret pr) KDF idB (keyGen pr S y).1 idA (keyGen pr S x).1 x =
      Spec.hashedKey (sharedSecret pr) KDF idA (keyGen pr S x).1 idB (keyGen pr S y).1 y :=
  Spec.hashedKey_symm _ _ (mike_correct M he hx hy).1

end MikeVerification.Refine.Protocol
