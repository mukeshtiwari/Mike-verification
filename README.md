# Mike-verification

Lean 4 / Mathlib formalisation of the MIKE post-quantum NIKE (`mike.pdf`).

## Layout

```
MikeVerification/
  Trusted/   -- the trust boundary, documented: no axioms, see below
  Math/      -- Params, Z[ω], the maximal order O₀, 𝔽_{p²}, Appendix F ideals (Ideal),
                Weierstrass/Montgomery curves and x-only doubling (Curves),
                the Costello–Hisil 4-isogeny formulas (Isogeny4) and their composition
                on abscissae (IsogenyChain), translations, rescalings and 2-isogenies as
                group homomorphisms (Isogeny2), the 4-isogeny as a homomorphism with kernel
                ⟨K⟩ (Isogeny4Hom), the chain on points with kernel ⟨[4]K⟩
                (IsogenyChainHom), the six Montgomery coefficients of a curve
                (Normalise),
                MIKE invariants, S_MIKE, Algorithm 3, Lemma H.1 (Invariants),
                Proposition H.2 and Theorem 4.2 in coordinate form (ThetaChange),
                level-2 theta coordinates on elliptic curves: theta doubling and the theta
                2-isogeny act on Mathlib points (Theta1), and the dimension-1 theta chain has
                kernel ⟨[4]T⟩ (Theta1Chain),
                an N+1 primality test in (ℤ/N)[i] (Primality)
  Spec/      -- MIKE as a NIKE: Figure 1, invariant-keyed NIKE, hashed NIKE of §4.4
  Impl/      -- executable MIKE: 𝔽_{p²}, curves, x-only 4-isogeny chains, theta coordinates
                (dims 2 and 4), gluing (Algs 5–10), SHA3-256, KeyGen/SharedSecret (Algs 1–4),
                the CTR_DRBG that seeds the reference test vectors (DRBG)
  Refine/    -- Impl ↔ Math/Spec theorems (Fp2, Curve, XOnly, Torsion, IsogenyChain,
                Normalise, Theta, ThetaIsogeny, WeilCodomain, ThetaProduct, ThetaChainProduct,
                Invariants, Protocol), the
                concrete parameter
                sets (Primes)
  Test/      -- known-answer tests for all six parameter sets; numerical checks of hypotheses;
                a build-time check that the headline theorems use only Lean's three standard
                axioms (Axioms)
```

Dependencies flow downward only: `Trusted → Math → Spec → Impl → Refine`, and `Test`
depends on `Impl`. No file declares an axiom.

`COVERAGE.md` maps each algorithm, lemma and theorem of the paper to its Lean statement and
says whether it is proved, assumed or tested.

Conventions for hypotheses: `Math` works over an arbitrary field, or over `Math.Params`, which
bundles `p`, `e`, `f` with the facts used about them. Theorems about the executable code in
`Refine` take `{p : ℕ} [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))]` (an instance of
`Params` provides both), except `Refine.Fp2`, which relates `Impl.Fp2` to `Math.Fp2` and so is
stated over `Params`.

## What is proved, assumed and tested

**Proved:**

- `Refine.Fp2`: the executable `𝔽_{p²}` is isomorphic to `QuadraticAlgebra (ZMod p) (-1) 0`.
- `Refine.Curve`: the executable affine group law (`add`, `neg`, `sub`, `dbl`, `smul`,
  `dblIter`) is Mathlib's group law on `W(K).Point`.
- `Refine.XOnly`: `xdbl` and `xdblIter` compute `x([2ⁿ]Q)`.
- `Refine.Torsion`: the torsion bases have the orders the paper requires. The run-time checks of
  `torsionBasis` are turned into a proof: whenever `torsionBasis`, `kernelData` or `setup`
  succeeds, the points returned are points `P`, `Q` of Mathlib's group of order exactly `2ⁿ`,
  independent (`aP + bQ = 0` forces `2ⁿ ∣ a, b`), with `[2ⁿ⁻¹]Q = (0, 0)`. `kernelData_spec`
  also identifies every point `kernelData` returns (Scholten basis of order 8, diagonal basis of
  order 16, chain kernel, gluing basis) as a combination of that basis, and
  `keyGen_kernel_spec` shows the KeyGen kernel generator `P₀ + [x]Q₀` has order `2^{e+2}` and,
  for odd `x`, does not lie above `(0, 0)`.
- `Math.Isogeny4` and `Refine.XOnly`: the Costello–Hisil 4-isogeny formulas
  (`fourIsogeny_correct`). For a kernel generator `K = (t, y₄)` of order 4 with
  `[2]K ≠ (0, 0)` on `E_A`: the coefficient is determined by `t`; the codomain constants are
  those of the elliptic curve `E_{A'}`, `A' = 4t⁴ − 2`; every point of `⟨K⟩` is sent to the
  point at infinity; every other point of `E_A(𝔽_{p²})` is sent to the abscissa of a nonzero
  point of Mathlib's `E_{A'}(𝔽_{p²})`.
- `Math.IsogenyChain` and `Refine.IsogenyChain`: the 4-isogeny chain of KeyGen is well defined.
  The 4-isogeny commutes with doubling on abscissae (`phi_dbl`), so it lowers the order of a
  point above its kernel by exactly 4 and keeps it away from `(0, 0)` (`ord_phi`). The
  executable chain, which follows a balanced strategy with a stack of intermediate points,
  computes the reference chain in which each kernel is obtained by repeated doubling
  (`fourIsogenyChain_spec`). Hence, whenever `setup` succeeds, for every valid secret key
  KeyGen applies each of its `e/2` four-isogenies to a kernel of exact order 4 whose double is
  not `(0, 0)`, never sends an intermediate point to infinity, and outputs `normalise` of a
  point of order 4 on an elliptic curve (`publicKey_spec`; `keyGen_chain_fastI`, … for the six
  parameter sets). The order predicate on abscissae used there is exactly the order of a point
  in Mathlib's group (`ord_iff`), so every kernel of the chain satisfies the hypotheses of
  `fourIsogeny_correct` (`fourIsogeny_correct_of_ord`).
- `Math.Isogeny2`, `Math.Isogeny4Hom` and `Refine.XOnly`: one 4-isogeny step is a group
  homomorphism with kernel `⟨K⟩`. `Math.Isogeny2` proves that translations `(x, y) ↦ (x − r, y)`,
  rescalings `(x, y) ↦ (s²x, s³y)` and the 2-isogeny with kernel `{0, (0, 0)}` are additive
  maps between curves `y² = x³ + a x² + b x`. Each proof works directly from Mathlib's
  chord-and-tangent law: three nonzero points sum to zero exactly when they lie on a line, and
  the map sends lines to lines. `Math.Isogeny4Hom.iso4` composes five such maps into a
  homomorphism `E_A → E_{4t⁴−2}`. Its kernel is exactly `⟨K⟩` (`ker_iso4`), and off the kernel
  its `x`-coordinate is `φ(x)` (`iso4_some`). `Refine.XOnly.fourIsogeny_hom` (and
  `fourIsogeny_hom_of_ord` for every step of the chain of KeyGen) shows that the executable
  `x`-only evaluation computes this homomorphism on abscissae.
- `Math.IsogenyChainHom` and `Refine.Normalise`: KeyGen computes an isogeny with kernel
  `⟨[4]K⟩`. `chain_hom` lifts the reference chain to points of Mathlib's groups by induction
  on the number of steps: the composite is a homomorphism whose kernel is exactly `⟨[4]K⟩`.
  `publicKey_isogeny` (and `publicKey_isogeny_fastI`, … in `Refine.Primes`) instantiates it
  with `K = P₀ + [x]Q₀`. For every valid secret key there is a homomorphism
  `Ψ : E_{M,0}(𝔽_{p²}) →+ E_{A'}(𝔽_{p²})` onto an elliptic curve, with `ker Ψ = ⟨[4]K⟩`, and the
  public key is the normalised coefficient of `E_{A'}`.
- `Math.Normalise` and `Refine.Normalise`: `normalise` is `NormaliseMontgomery` (Remark 4.1).
  The Montgomery coefficients `c` of the curves with the `j`-invariant of `E_A` are exactly the
  six values computed from a point of order 4 (`jMont_eq_iff`), so `normalise` returns the
  largest `c` with `c² ≠ 4` such that `E_c` has the `j`-invariant of `E_A` or its Frobenius
  conjugate (`normalise_spec`). It depends on nothing but that `j`-invariant up to conjugation
  (`normalise_eq_of_jMont`). Hence the public key is the normalised Montgomery coefficient of
  the codomain of the chain (`publicKey_normalised`), and an honest public key passes the
  canonical-key check of SharedSecret whenever `kernelData` succeeds on it (`canonical_check`).
- `Refine.ThetaIsogeny`: algebraic consistency of the theta formulas. Lemma H.5 is self-dual
  (the Hadamard transform maps the quadrics `F₁, …, F₆` to combinations of themselves on
  `[i]`-symmetric points), so a codomain null point satisfies it as soon as the dual null
  point output by Algorithm 4 does; the 2-isogeny and doubling formulas commute with the
  action of `[i]`; `[2]0 = 0`; and doubling is the composition of two 2-isogeny steps.
- `Math.Theta1` and `Refine.ThetaProduct`: what the dimension-4 doubling and 2-isogeny
  formulas compute on products of elliptic curves. In dimension 1, a level-2 theta point
  `(θ₁ : θ₂)` with null point `(a : b)` corresponds to a point of the Montgomery curve with
  `A = -(α + 1/α)`, `α = (a² + b²)/(2ab)`. On these points the theta doubling is `[2]`
  (`double_rep`), and the theta 2-isogeny is a group homomorphism `Theta1.iso` with kernel
  `{0, (α, 0)}`, built from a translation, a Vélu 2-isogeny and a rescaling (`iso_rep`). The
  Hadamard transform of `Impl.Theta` tensorizes on product points (`had_prod4`). For the
  `[i]`-symmetric product null point of `E₀ × E₁ × E₁ × E₀`, `Struct4.double` therefore
  computes `[2]` on each factor (`double_rep4`), and `isogenyEval` computes the product of
  the theta 2-isogenies (`isogenyEval_rep4`). Algorithm 4 followed by `Struct4.ofInvDual`,
  fed with product points satisfying the kernel condition, returns the product inverse dual
  null point and a theta structure of the product of the codomain curves
  (`isogenyCodomain_prod`). So a whole step of the dimension-4 chain (codomain, evaluation,
  doubling on the codomain) is verified on products, and steps compose
  (`ProdStruct.double_rep4`, `Rep4.isogenyEval`). The quadrics of Lemma H.5(2) hold at
  symmetric product null points (`weilQuadrics_prod4`). An example over `𝔽₂₃` shows that
  the hypotheses can be satisfied.
- `Math.Theta1` (kernel condition): the points consumed by Algorithm 4 are 8-torsion points
  above the kernel. If the image of `T` under the theta 2-isogeny has theta coordinates
  `(x : 0)`, then `[4]T = (α, 0)`, and `[2]ψ(T)` is the kernel generator of the next step
  (`kernel_cond`; on products, `ThetaProduct.kernel_cond_factor`). The condition holds exactly
  when `[2]T = (a/b, ±y)` (`kernel_cond_iff`), and then for one of the two signs of `s`
  (`cond_of_two_nsmul`). The other 8-torsion points above `(α, 0)`, with `[2]T = (b/a, ±y)`,
  are not compatible with the theta structure.
- `Refine.ThetaChainProduct`: started on a product theta structure and product kernel points,
  the whole dimension-4 chain `Impl.Theta.isogenyChain` (balanced strategy, Algorithm 4,
  evaluations, doublings) follows `Chain1`, the same strategy run factorwise with the
  dimension-1 formulas. Whenever `Chain1` succeeds with null points `N'`, the
  implementation's codomain null point is a nonzero multiple of the product null point of
  `N'` (`isogenyChain_prod`, `isogenyChain_ofNull_prod`). An example over `𝔽₂₃` shows that
  `Chain1` can succeed. On null points, `Chain1` is two dimension-1 chains
  (`Chain1.isogenyChain_eq`), so the implementation's chain on `E₀ × E₁ × E₁ × E₀` computes
  `E'₀ × E'₁ × E'₁ × E'₀`, where `Φⱼ : Eⱼ(F) →+ E'ⱼ(F)` is a group homomorphism with kernel
  exactly `⟨[4]Tⱼ⟩` for the kernel points `Tⱼ` (`isogenyChain_prod_hom`). For diagonal kernel
  points `(σ, σ)`, `σ = (θ₀, θ₁, θ₁, θ₀)`, no step is degenerate and the hypothesis that
  `Chain1` succeeds goes (`isogenyChain_diag_hom`).
- `Math.Theta1Chain`: the dimension-1 theta isogeny chain (the balanced strategy of
  `Impl.Theta.isogenyChain`, reading each codomain off the kernel point it consumes) on
  Mathlib points. If `θ` represents `T` with `[2^e]T = (a/b, y)`, every step is a theta
  2-isogeny, and their composite `Φ : E_{a,b}(F) →+ E'(F)` has kernel exactly `⟨[4]T⟩`, cyclic
  of order `2^e` (`chain_hom`). The proof tracks the strategy: every list entry of order `o`,
  with `n` steps to go, represents `Φᵢ([2^(n-o)]T)`, and `fill` always stops at an entry of
  order 1. For this, `Theta1.IsoData` asks only `(r² : s²) = (a² + b² : a² - b²)`, since the
  chain never normalises its null points, and the data of each step is read off the kernel
  point (`isoData_of_two_nsmul`; the square root of `α` is `((a/b)² - 1)/(2y)`).
- `Refine.Theta`: the Hadamard transforms are the character sums and square to `2^g`. The
  fast compressed transform agrees with the full one on `[i]`-symmetric points, and
  compression and the pseudo-inverse are correct.
- `Math.Ideal`: the reduced norm and conjugation on `O₀`, and Examples 2.2 and 2.4. Also
  Lemma F.2, Corollary F.1 and the 2-adic valuations of `nrd γ'`.
- `Math.Curves`: `E₀` has `j = 1728`, the setup isomorphism is correct, and x-only doubling is
  correct.
- `Math.Invariants`: `S_MIKE` fixes `0`, Lemma H.4 holds, Algorithm 3 computes `J_MIKE`, and
  Lemma H.1 (the invariants are squares of the `[i]`-adapted coordinates of Cor. G.3).
- `Math.ThetaChange`: `|S_MIKE| = 72`; Proposition H.2 (every `GL₄(𝔽₂)` index permutation
  preserving the `[i]`-odd indices induces an element of `S_MIKE`), by kernel computation;
  hence Theorem 4.2 (⇒) in coordinate form: a change of `[i]`-adapted theta structure acts on
  `I_MIKE` by `S_MIKE` and a scalar.
- `Refine.Theta`/`Refine.Protocol`: the computed theta null points are `[i]`-symmetric
  (Lemma H.5(1)).
- `Refine.Invariants`: on any theta null point satisfying Lemma H.5, the executable invariants
  are exactly `J_MIKE` normalised by `λ = 2/I₀`, so they are invariant under the conclusion
  of Theorem 4.2.
- `Spec.Protocol` and `Refine.Protocol`: `mike_correct` and `mike_hashed_correct`, i.e.
  correctness of the executable `SharedSecret` and of `MIKE.SharedKey`. Honest keys are the
  concrete set `ValidSk` (`x ≡ 3 mod 8`, `x < 2^e`), proved to be exactly the image of the
  sampling map `skOfBytes`; `mike_correct_bytes` states correctness for any two sampled keys
  with no validity hypothesis.
- `Math.Primality` and `Refine.Primes`: the six primes `p = c · 2^f − 1` are prime. The
  proof is an `N + 1` test in `(ℤ/N)[i]`: Frobenius on `(ℤ/q)[i]` for the least prime factor
  `q`. Each certificate is a small `t` with `α = (t + i)^(p−1)` and the factorisation of `c`.
  The kernel checks it with `decide +kernel` in about a second, with no `native_decide`.
  `Refine.Primes` also builds `Math.Params` for each set and states `mike_correct_fastI`, …,
  which need no primality hypothesis.

**Assumed** (as fields of the hypothesis structure `Refine.Protocol.MikeModel`, not as axioms):

- two run-time conditions on the public key of an honest secret key: it is not in `𝔽_p`
  (`notFp`), and the torsion-basis search succeeds on its curve (`basis`). Everything else
  SharedSecret checks is proved to pass for honest keys (`sharedCodomain_isSome`: decoding,
  the canonical-key check, the shape of the gluing output);
- commutativity of the module action, with gluing (Theorem 4.1): the codomains computed by
  honest parties are isomorphic. The set of honest keys is fixed (`ValidSk`), not a field of
  the model, so the model cannot be satisfied vacuously;
- the Mumford-theoretic core of Theorem 4.2 (Lemmas H.2–H.3 and the theta transformation
  formula): `[i]`-adapted null points of isomorphic fourfolds differ by an index permutation
  fixing `0`, signs and a scalar. The paper's form, with a `GL₄(𝔽₂)` permutation, is
  stronger (`thetaChange_of_linear`);
- Lemma H.5(2), the quadrics `F₁, …, F₆`, for honestly computed null points.

Earlier versions also assumed that the `[i]`-even adapted coordinates of computed null points
are nonzero. That is no longer needed: the hash depends only on `I₀` and the power sums
`J_n`, and these rescale correctly under any change of theta structure, with or without zero
coordinates (`Math.Invariants.imike_of_thetaChange`,
`Refine.Invariants.absoluteInvariants_congr_of_J`). The paper's `S_MIKE` form of Theorem 4.2,
which does need nonvanishing, is still proved (`Refine.Protocol.thm42`).

The generic theorems also take `[Fact pr.p.Prime]`, `[Fact (¬ IsSquare (-1 : ZMod p))]`,
`4 ≤ e`, `e` even, and `setup pr = some S`. All but the last are proved for the six concrete
parameter sets (`Refine.Primes`); that `setup` succeeds is checked by the known-answer tests.

See `Trusted/Axioms.lean`.

**Tested** (`#guard`, the build fails on a mismatch):

- KeyGen, key encodings and SharedSecret for all six parameter sets against the reference
  implementation's test vectors;
- SHA3-256 against the FIPS 202 vectors;
- differentially against mike_rs (see below);
- for all six parameter sets, on the codomains of the test vectors: the hypotheses `notFp` and
  `basis` on both public keys, Lemma H.5, the adapted-coordinate conditions, `J₁ = 3I₀` and
  `J_MIKE(X_AB) = J_MIKE(X_BA)` (`Test/Invariants.lean`);
- the CTR_DRBG: AES-256 against FIPS 197 C.3, and the seeds of the reference test vectors
  reproduce all twelve secret keys.

**Not covered:**

- that `E_{A'}` is the quotient `E_{M,0}/⟨[4]K⟩` in the sense of algebraic geometry. KeyGen's
  homomorphism is given by explicit rational maps and has kernel `⟨[4]K⟩` on `𝔽_{p²}`-points.
  Mathlib has no isogenies, degrees or quotients by finite subgroups, so the kernel over the
  algebraic closure and the uniqueness of the codomain up to isomorphism cannot be stated;
- that `P`, `Q` generate all of `E[2ⁿ]` (they generate a subgroup `≅ (ℤ/2ⁿ)²`; equality needs
  `#E[2ⁿ] = 4ⁿ`, which Mathlib does not have);
- what the theta 2-isogeny, gluing and doubling formulas compute on fourfolds that are not
  products of elliptic curves. This is where MIKE's chain lives after the gluing, and Mathlib
  has no abelian varieties of dimension > 1. `Refine.ThetaProduct` covers products of four
  elliptic curves, except the dimension-2 gluing formulas, and `Refine.ThetaChainProduct` the
  whole chain on products (a product of chains of 2-isogenies with kernels `⟨[4]Tⱼ⟩`). A
  gluing step never starts from a product kernel, so none of this applies to it. The formulas are
  exercised by the KATs, and `Refine.ThetaIsogeny` proves their
  algebraic consistency. The quadrics of Lemma H.5(2) at a codomain do not follow formally
  from the formulas (they fail on random inputs), so `weilQuadrics` stays a hypothesis.

## Differential testing against mike_rs

`scripts/difftest.py` drives the Lean implementation (compiled as the `mike_diff` executable,
`MikeVerification/Test/DiffMain.lean`) and the Rust reference implementation
[mike_rs](https://github.com/tensor-MIKE/mike_rs) with identical inputs and compares their
outputs byte for byte. The inputs are:

- honest key pairs with random secrets: KeyGen, then SharedSecret in both directions;
- edge-case secrets;
- malformed public keys: random bytes, `A ∈ 𝔽_p`, singular `A = ±2`, non-canonical
  encodings, wrong lengths, non-normalised coefficients `−A`, `conj A`, `−conj A`, and random
  ordinary curves.

A case passes when both implementations accept with the same output or both reject.

```
scripts/setup_mike_rs.sh          # clones mike_rs at the tested commit, builds the Rust driver
lake build mike_diff
python3 scripts/difftest.py --lean .lake/build/bin/mike_diff \
    --rust scripts/mike_diff_rs/target/release/mike_diff_rs --pairs 20
python3 scripts/difftest.py --rigorous --lean .lake/build/bin/mike_diff \
    --rust scripts/mike_diff_rs/target-rig/release/mike_diff_rs --pairs 10
```

The last runs (mike_rs commit `29052e0`) produced no differences:

- FastMIKE I, III and V: 126 KeyGen and 177 SharedSecret cases;
- RigorousMIKE I, III and V: 66 KeyGen and 117 SharedSecret cases.

The first run differed on malformed keys only. The Lean implementation then accepted
non-canonical or over-long encodings and non-normalised coefficients that mike_rs rejects.
`Impl.Mike` now applies the same checks: `decodePk?` decodes strictly, and `sharedCodomain`
checks that the key is normalised.

## Building

```
lake build
```

A full build from scratch evaluates all KATs and takes a few minutes.

## Continuous integration

`.github/workflows/lean_action_ci.yml` runs two jobs on every push and pull request:

- `build`: `lake build`, which also runs every `#guard`;
- `difftest`: builds `mike_diff` and the mike_rs driver, then runs `scripts/difftest.py` for
  FastMIKE and RigorousMIKE (3 key pairs per parameter set by default, configurable when the
  workflow is started by hand).
