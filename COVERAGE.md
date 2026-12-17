# Paper-to-Lean coverage

This table maps the numbered items of `mike.pdf` to the Lean development. Declaration names are
given relative to the namespace `MikeVerification`, except `Params.…`, which is at the root.
The files are under `MikeVerification/`.

Status:

- **Proved**: a Lean theorem, with no axioms beyond Lean's three (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Proved (part)**: the algebraic or coordinate content is proved. The rest is noted.
- **Assumed**: a field of the hypothesis structure `Refine.Protocol.MikeModel`. It is not an
  axiom.
- **Tested**: checked by `#guard` (known-answer tests, FIPS vectors, numerical checks on all six
  parameter sets) or by differential testing against mike_rs. A mismatch fails the build or the
  CI job.
- **Implemented**: executable Lean code that runs in KeyGen/SharedSecret. It has no
  specification theorem, so it is covered only by the tests.
- **Not formalised**: outside the scope of this development. Most of these items need abelian
  varieties of dimension > 1, theta functions or security games, none of which Mathlib has.

## Main body

| Paper | Lean | Status |
|---|---|---|
| Figure 1 (NIKE from a commutative action) | `Spec.ActionNIKE`, `Spec.ActionNIKE.correct` | Proved |
| Example 2.2 (`M_I = ρ₀(I)`) | `Params.O₀.ρ₀_ideal_elem`, `ρ₀_ideal_gen` (in `Math/Ideal.lean`) | Proved |
| Example 2.4 (Hermitian form) | `Params.O₀.mul_conj_eq_herm` | Proved |
| Theorems 2.1–2.5 (module action on abelian varieties) | — | Not formalised. Commutativity (Theorem 2.3 as used by Theorem 4.1) is assumed: `MikeModel.commute` |
| Corollary 3.1 (secret generator `γ = (ω − 1)(1 − x i)`) | `Params.O₀.gamma`, `gamma_mul`, `nrd_gamma` | Proved (part): the quaternion computation. The isogeny it defines is not formalised |
| Remark 4.1 (`NormaliseMontgomery`) | `Math.Montgomery.jMont_eq_iff`; `Refine.Normalise.normalise_spec`, `normalise_eq_of_jMont`, `publicKey_normalised` | Proved |
| Algorithm 1 (KeyGen) | `Impl.Mike.keyGen`; `Refine.Torsion.keyGen_kernel_spec`; `Refine.IsogenyChain.fourIsogenyChain_spec`, `publicKey_spec`; `Math.Isogeny4.chain_hom`; `Refine.Normalise.publicKey_isogeny` (`publicKey_isogeny_fastI`, … in `Refine.Primes`) | Proved: the chain is well defined; it computes a group homomorphism `E_{M,0}(𝔽_{p²}) → E_{A'}(𝔽_{p²})` with kernel exactly `⟨[4]K⟩`, `K = P₀ + [x]Q₀`; and the public key is the normalised coefficient of `E_{A'}`. Not stated: that `E_{A'}` is the quotient in the sense of algebraic geometry (Mathlib has no isogenies or quotients). Tested (KATs, difftest) |
| Remark 4.2, Remark F.1 (key validation) | `Impl.Mike.decodePk?`, `sharedCodomain`; `Refine.Protocol.decodePk?_encodePk`, `Refine.Normalise.canonical_check` | Proved for honest keys. Rejection of malformed keys: Tested (difftest) |
| Theorem 4.1 (kernel of the 4-dimensional isogeny; commutativity) | `Refine.Torsion.kernelData_spec`; `MikeModel.commute` | Proved (part): the kernel points are the stated combinations of a basis of the stated orders. The isomorphism of the two codomains is Assumed |
| Algorithm 2 (SharedSecret) | `Impl.Mike.sharedSecret`; `Refine.Protocol.sharedCodomain_isSome`, `mike_correct`, `mike_correct_bytes` | Proved, from `MikeModel`. Of SharedSecret's run-time checks on an honest key, only `notFp` and `basis` are assumed |
| Definition 4.1, Remark 4.3, Proposition 4.1 (Weil type) | — | Not formalised |
| Definition 4.2 (`I_MIKE`) | `Math.Invariants.IMIKE` | Definition |
| Theorem 4.2 (⇒: isomorphic fourfolds have equal invariants) | `Math.Invariants.thm42_of_thetaChange`, `propH2`, `JMIKE_congr`, `imike_of_thetaChange`; `Refine.Protocol.thm42` | Proved (part): the coordinate form follows from the theta transformation formula, which is Assumed (`MikeModel.thetaChange`). Correctness uses only the rescaling of `I₀` and `J_n` (`imike_of_thetaChange`), which needs neither a `GL₄(𝔽₂)` permutation nor nonvanishing |
| Definition 4.3, Theorem 4.3 (invariants determine the class) | `Math.Invariants.JMIKE` | Definition. Theorem 4.3 is Not formalised; correctness uses only Theorem 4.2 (⇒) |
| Algorithm 3 (AbsoluteMIKEInvariants) | `Math.Invariants.alg3_eq`, `alg3_wequiv`; `Refine.Invariants.absoluteInvariants_eq`, `absoluteInvariants_congr`, `absoluteInvariants_congr_of_J` | Proved |
| §4.4 (hashed NIKE) | `Spec.hashedKey_symm`; `Refine.Protocol.mike_hashed_correct` | Proved, from `MikeModel` |
| §4.5 (six parameter sets) | `Refine.Primes` (primality certificates, `mike_correct_fastI`, …); `Test.KAT` | Proved (primality, `4 ≤ e`, `e` even); `setup` succeeding is Tested |
| §5, Appendices I–J (security) | — | Not formalised |

## Appendices A–E

| Paper | Lean | Status |
|---|---|---|
| Appendices A, B (modules, the action on APGS) | — | Not formalised |
| Corollary C.2, §C.3 (`E₀ ≅ E₀'`, `j = 1728`) | `Math.setup_iso`, `Math.E₀_j`, `Math.setup_isElliptic` (in `Math/Curves.lean`) | Proved |
| Lemmas C.1–C.3, Theorem C.1 (Weil restriction, Scholten isogeny) | — | Not formalised |
| Appendix D (⊗-MIKE) | — | Not formalised |
| Theorem E.1 (theta 2-isogeny formulas) | `Impl.Theta.isogenyCodomain`, `isogenyEval`; `Refine.ThetaIsogeny.isogenyEval_tauAct`, `double_eq_isogeny_comp`, `nullRel_isogenyCodomain` | Proved (part): `[i]`-equivariance, `[2]0 = 0`, doubling as two steps. On products of elliptic curves (`Refine.ThetaProduct.isogenyEval_rep4`, `double_rep4`; `Math.Theta1.iso_rep`, `double_rep`), `isogenyEval` is the product of theta 2-isogenies (homomorphisms with kernel `{0, (α, 0)}`) and doubling is `[2]`. The geometric meaning on non-product fourfolds is Not formalised. Tested |
| Algorithm 4 (WeilCodomain) | `Impl.Theta.weilCodomain`; `Refine.ThetaIsogeny.weilQuadrics_ofInvDual`, `ofInvDual_invNull_isSym` | Proved (part): Lemma H.5 transfers from the dual null point, and the output is `[i]`-symmetric. On products of elliptic curves it returns the product inverse dual null point (`Refine.ThetaProduct.weilCodomain_sim`, `isogenyCodomain_prod`), and the points it consumes are 8-torsion points above the kernel (`Math.Theta1.kernel_cond`, `kernel_cond_iff`). On products, the whole chain computes the product of two dimension-1 chains of theta 2-isogenies, with kernels `⟨[4]T₀⟩` and `⟨[4]T₁⟩` (`Refine.ThetaProduct.isogenyChain_prod_hom`; unconditionally for diagonal kernel points, `isogenyChain_diag_hom`; `Math.Theta1.Chain.chain_hom`). Tested |

## Appendix F (kernels, gluing)

| Paper | Lean | Status |
|---|---|---|
| Theorem F.1, Proposition F.1, Lemma F.3 (kernel of the 2ᵉ-isogeny, symplectic basis) | `Impl.Mike.kernelData`; `Refine.Torsion.kernelData_spec`, `torsionBasis_spec` | Proved (part): the bases have exact orders `2ⁿ` and are independent, with `[2ⁿ⁻¹]Q = (0, 0)`. That they generate `E[2ⁿ]` needs `#E[2ⁿ] = 4ⁿ`, which is not in Mathlib |
| Lemma F.1 (`nrd α + nrd β = nrd γ`) | `Params.O₀.norm_alphaF_add_norm_betaF` | Proved |
| Lemma F.2 (`γ' = α + β i`, 2-adic valuations) | `Params.O₀.gamma'_eq`, `two_pow_dvd_nrd_gamma'`, `two_pow_e_dvd_nrd_gamma'` | Proved |
| Corollary F.1 | `Params.O₀.corollaryF1`, `odd_norm_alphaF_betaF` | Proved |
| Definition F.1, Theorem F.2 (gluing isogeny) | `Impl.Gluing.gluingIsogeny`; `Refine.Protocol.gluingIsogeny_length` | Implemented. Only the output shape is proved. Tested |
| Theorem F.3, Lemma F.4, Corollary F.2 (theta structure on `E × Eσ`) | `Impl.Gluing`, `Impl.Theta` | Implemented. Tested |
| Lemmas F.5, F.6 (symplectic changes of basis) | `Impl.Gluing.symmetricCob`, `Impl.Theta.scholtenCob` | Implemented. Tested |
| Algorithms 5–10 (Scholten gluing, gluing codomain, basis, compute, eval) | `Impl.Gluing.scholtenIsogeny`, `dimFourGluing`, `diagonalIsogeny`, `gluingIsogeny`, … | Implemented. Tested |

## Appendices G–H (automorphisms, invariants)

| Paper | Lean | Status |
|---|---|---|
| Lemmas G.1, G.2, Proposition G.1, Corollaries G.1, G.2 | — | Not formalised |
| Proposition G.3, Corollary G.3 (`[i]`-adapted coordinates; odd ones vanish) | `Math.Invariants.adapted`, `adapted_odd_eq_zero` | Proved (coordinate form, for `[i]`-symmetric null points) |
| Lemma H.1 (`I_k = b²`) | `Math.Invariants.IMIKE_eq_adapted_sq` | Proved |
| Definition H.1, Remark H.2 (`S_MIKE`, order 72) | `Math.Invariants.SMIKE`, `SMIKE_fix_zero`; `smikeList_length` (in `Math/ThetaChange.lean`) | Proved |
| Theorem H.1, Lemmas H.2, H.3, Proposition H.1 (theta structures of isomorphic fourfolds differ by a `GL₄(𝔽₂)` permutation, signs and a scalar) | `MikeModel.thetaChange`; `Refine.Protocol.thetaChange_of_linear` | Assumed, in a weaker form: any index permutation fixing `0` instead of a `GL₄(𝔽₂)` one |
| Proposition H.2 (index permutations preserving `[i]`-odd indices act by `S_MIKE`) | `Math.Invariants.propH2` (in `Math/ThetaChange.lean`) | Proved (kernel computation) |
| Lemma H.4 (`S_MIKE` and scalars preserve `J_MIKE`) | `Math.Invariants.JMIKE_congr` | Proved |
| Lemma H.5(1) (null points are `[i]`-symmetric) | `Refine.Theta.isogenyChain_isSym`; `Refine.Protocol.sharedCodomain_isSym` | Proved |
| Lemma H.5(2) (quadrics `F₁, …, F₆`) | `MikeModel.weilQuadrics`; `Refine.ThetaIsogeny.weilQuadrics_had_iff` | Assumed. Self-duality is Proved. Proved at symmetric product null points (`Refine.ThetaProduct.weilQuadrics_prod4`). Tested on all six parameter sets (`Test.Invariants`) |
| Nonvanishing of the `[i]`-even adapted coordinates | hypothesis of `Refine.Protocol.thm42` | Not needed for correctness (`Math.Invariants.imike_of_thetaChange`); used only for the `S_MIKE` form of Theorem 4.2. Tested on all six parameter sets |
| Lemmas H.6–H.9 (proof of Theorem 4.3) | — | Not formalised |

## Components with no numbered statement in the paper

| Component | Lean | Status |
|---|---|---|
| `𝔽_{p²}` arithmetic | `Refine.Fp2` (isomorphism with `QuadraticAlgebra (ZMod p) (-1) 0`) | Proved |
| Affine group law, scalar multiplication | `Refine.Curve` | Proved |
| x-only doubling | `Math.xdbl_spec`; `Refine.XOnly.xdbl_correct`, `xdblIter_correct` | Proved |
| Costello–Hisil 4-isogeny (one step) | `Math.Isogeny4`, `Math.Isogeny2`, `Math.Isogeny4Hom.iso4`, `ker_iso4`, `iso4_some`; `Refine.XOnly.fourIsogeny_correct`, `fourIsogeny_hom` | Proved: a group homomorphism `E_A → E_{4t⁴−2}` with kernel `⟨K⟩`, computed on abscissae by the executable formulas |
| Torsion-basis search | `Refine.Torsion.torsionBasis_spec` | Proved (orders, independence); the search succeeding on honest public keys is Assumed (`MikeModel.basis`) |
| Secret-key sampling | `Refine.Protocol.validSk_iff`, `skOfBytes_valid` | Proved: `ValidSk` is exactly the image of `skOfBytes` |
| CTR_DRBG (AES-256) seeding the reference test vectors | `Impl.DRBG`; `Test.KAT` | Tested: AES-256 against FIPS 197 C.3; the seeds reproduce all twelve test-vector secret keys |
| SHA3-256 | `Impl.SHA3`; `Test.KAT` | Tested (FIPS 202 vectors) |
| Public key not in `𝔽_p` for honest keys | `MikeModel.notFp` | Assumed. Tested on all six parameter sets |
| Byte-for-byte agreement with mike_rs | `scripts/difftest.py` | Tested (CI and manual runs) |
