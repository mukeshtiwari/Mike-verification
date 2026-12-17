import Mathlib

/-!
# Trusted base

**This development declares no axioms.** The results of the MIKE paper that are not proved
here enter as *explicit hypotheses*, bundled in the structure
`MikeVerification.Refine.Protocol.MikeModel` and consumed by the correctness theorems
`Refine.Protocol.mike_correct` and `Refine.Protocol.mike_hashed_correct`. A `MikeModel` for
parameters `pr` and setup `S` consists of:

* `notFp` and `basis`: the public key of an honest secret key is not in `𝔽_p`, and the
  torsion-basis search of SharedSecret succeeds on its curve. These are the only two ways the
  implementation can still reject an honest key: decoding, the canonical-key check and the
  shape of the gluing output are proved (`Refine.Protocol.sharedCodomain_isSome`). "Honest" is
  not a parameter of the model: it is the predicate `Refine.Protocol.ValidSk`
  (`x ≡ 3 mod 8`, `x < 2^e`), proved to be the image of the sampling map `skOfBytes`. So the
  hypotheses cannot be satisfied vacuously, and `mike_correct_bytes` has no validity
  hypothesis left.
* `commute`: the codomains computed by honest parties are isomorphic abelian fourfolds. This
  is the commutativity of the module action (Theorem 2.3, Appendix B) together with Kani's
  lemma and the gluing of Theorem 4.1 (Algorithms 5–10).
* `thetaChange`: the Mumford-theoretic core of Theorem 4.2 (Lemmas H.2, H.3 and the theta
  transformation formula [Dar25b, Thm 6.2.10], [Rob23, App. B.1]). In the `[i]`-adapted
  coordinates of Corollary G.3 (`Math.Invariants.adapted`), the theta null points of isomorphic
  fourfolds are related by `b (π i) = λ ε_i b' i` with `π` an index permutation fixing `0`,
  signs `ε_i = ±1` and a scalar `λ`. The paper gives `π` as the permutation of a matrix in
  `GL₄(𝔽₂)` (`Math.Invariants.linOf`); that form implies this one
  (`Refine.Protocol.thetaChange_of_linear`), and linearity is not needed.
  The rest of Theorem 4.2 is proved: the rescaling of `I₀` and of the power sums `J_n`, which
  is all the hash needs (`Math.Invariants.imike_of_thetaChange`), and the paper's `S_MIKE`
  form via Lemma H.1 and Proposition H.2, the `GL₄(𝔽₂)` computation that the paper does in
  SageMath (`thm42_of_thetaChange`, `Refine.Protocol.thm42`).
* `weilQuadrics`: Lemma H.5(2): the quadrics `F₁, …, F₆` of Eq. (23) vanish at honestly
  computed theta null points. (Lemma H.5(1), the `[i]`-symmetry, is proved for the implementation:
  `Refine.Protocol.sharedCodomain_isSym`.) By `Refine.ThetaIsogeny.weilQuadrics_ofInvDual` it is
  enough to know the quadrics at the *dual* null point output by Algorithm 4, because Lemma H.5
  is stable under the Hadamard transform. It is not a formal consequence of the isogeny
  formulas: the quadrics fail at the codomain computed from random inputs.

Earlier versions also assumed `nonvanishing`: the ten `[i]`-even adapted coordinates of an
honestly computed null point are nonzero (genericity). It is no longer a hypothesis. It is
needed for the `S_MIKE` form of Theorem 4.2 (an `[i]`-odd index could otherwise be sent to an
even index with a zero coordinate), but the hashed invariants agree without it: such indices
only meet zero coordinates, which do not contribute to the power sums
(`Math.Invariants.imike_of_thetaChange`, `Refine.Invariants.absoluteInvariants_congr_of_J`).

`Test/Invariants.lean` evaluates `notFp`, `basis` and `weilQuadrics` (and the former
`nonvanishing`), and the consequence `J_MIKE(X_AB) = J_MIKE(X_BA)` of `commute` and
`thetaChange`, on the known-answer vectors of all six parameter sets.

Proved since the first version, and no longer in the "tested only" list:

* the torsion bases (`Refine.Torsion`): whenever `torsionBasis`, `kernelData` or `setup`
  succeeds, the points are a basis of order exactly `2ⁿ` of a subgroup `≅ (ℤ/2ⁿ)²` of Mathlib's
  group of points, with `Q` above `(0, 0)`. (`setup` now validates its output with the same
  checks as `torsionBasis`; `Impl.Mike.Setup.check`.)
* the Costello–Hisil 4-isogeny formulas (`Math.Isogeny4`, `Refine.XOnly.fourIsogeny_correct`):
  one step maps the kernel to the point at infinity and every other point of `E_A` to a point
  of the codomain curve `E_{A'}`;
* that one 4-isogeny step is a group homomorphism with kernel `⟨K⟩` (`Math.Isogeny2`,
  `Math.Isogeny4Hom`, `Refine.XOnly.fourIsogeny_hom`): it is built from translations, two
  2-isogenies with kernel `{0, (0, 0)}` and a rescaling, each proved additive from the
  chord-and-tangent law, and the executable `x`-only evaluation computes it on abscissae;
* that the 4-isogeny chain of KeyGen is well defined (`Math.IsogenyChain`,
  `Refine.IsogenyChain.publicKey_spec`): a step commutes with doubling on abscissae, the
  strategy-based chain computes the reference chain, and so every step is applied to a kernel
  of exact order 4 whose double is not `(0, 0)`, the precondition of the formulas;
* that KeyGen computes an isogeny with kernel `⟨[4]K⟩` (`Math.IsogenyChainHom.chain_hom`,
  `Refine.Normalise.publicKey_isogeny`): the composite of the `e/2` steps is a group
  homomorphism `E_{M,0}(𝔽_{p²}) →+ E_{A'}(𝔽_{p²})` with kernel exactly `⟨[4]K⟩`, and the public
  key is the normalised coefficient of `E_{A'}`;
* `normalise` (`Math.Normalise`, `Refine.Normalise`): it returns the largest Montgomery
  coefficient of a curve with the `j`-invariant of the codomain of the chain, or its conjugate;
  honest public keys pass the canonical-key check of `sharedCodomain`.

Still outside the proved part, and checked only by the known-answer tests (`Test/KAT.lean`):

* that `E_{A'}` is "the" quotient `E_{M,0}/⟨[4]K⟩` in the sense of algebraic geometry. The
  homomorphism of `publicKey_isogeny` is given by explicit rational maps and has the right
  kernel on `𝔽_{p²}`-points, but Mathlib has no isogenies, degrees or quotients of elliptic
  curves by finite subgroups, so neither the kernel over the algebraic closure nor the
  uniqueness of the codomain up to isomorphism can be stated;
* that the basis generates all of `E[2ⁿ]` (this needs `#E[2ⁿ] = 4ⁿ`);
* the geometric meaning of the theta-model 2-isogeny, gluing and doubling formulas
  (`Impl.Theta`, `Impl.Gluing`) on fourfolds that are not products of elliptic curves.
  `Refine.ThetaIsogeny` proves their algebraic consistency (`[i]`-equivariance, `[2]0 = 0`,
  doubling as two 2-isogeny steps). On products of elliptic curves, `Refine.ThetaProduct`
  proves that doubling is `[2]`, that the 2-isogeny formula is a product of 2-isogenies,
  that Algorithm 4 returns the product codomain from 8-torsion points above the kernel, and
  (`Refine.ThetaChainProduct`, `Math.Theta1Chain`) that the whole chain computes a product of
  chains of 2-isogenies with kernels `⟨[4]Tⱼ⟩`;
* that the deterministic choices agree with `mike_py` byte for byte (`Impl.Curve.torsionBasis`,
  `Impl.Mike.normalise`).

The generic correctness theorems take `[Fact pr.p.Prime]` and `4 ≤ pr.e` as arguments. For the
six concrete parameter sets of §4.5 both are proved (`Refine/Primes.lean`; primality by the
kernel-checked `N + 1` certificates of `Math/Primality.lean`), and `mike_correct_fastI`, … need
only a `MikeModel`.

These four hypotheses cannot be proved in Mathlib today. They are statements about principally
polarised abelian fourfolds, theta structures and isogenies between them (Kani's lemma, the
theta transformation formula, Mumford's quartic relations). Mathlib has elliptic curves but no
abelian varieties of higher dimension, no theta functions and no Mumford theory.

To audit, run `#print axioms MikeVerification.Refine.Protocol.mike_correct`. It lists only
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace MikeVerification.Trusted

end MikeVerification.Trusted
