import Mathlib

/-!
# Trusted base

**This development declares no axioms.** The results of the MIKE paper that are not proved
here enter as *explicit hypotheses*, bundled in the structure
`MikeVerification.Refine.Protocol.MikeModel` and consumed by the correctness theorems
`Refine.Protocol.mike_correct` and `Refine.Protocol.mike_hashed_correct`. A `MikeModel` for
parameters `pr` and setup `S` consists of:

* `commute`: for honest secret keys, both parties' codomain computations succeed and produce
  isomorphic abelian fourfolds. This is the commutativity of the module action (Theorem 2.3,
  Appendix B) together with Kani's lemma and the gluing of Theorem 4.1 (Algorithms 5–10).
* `thetaChange`: the Mumford-theoretic core of Theorem 4.2 (Lemmas H.2, H.3 and the theta
  transformation formula [Dar25b, Thm 6.2.10], [Rob23, App. B.1]). In the `[i]`-adapted
  coordinates of Corollary G.3 (`Math.Invariants.adapted`), the theta null points of isomorphic
  fourfolds are related by `b (π i) = λ ε_i b' i` with `π` the index permutation of a matrix in
  `GL₄(𝔽₂)` (`Math.Invariants.linOf`), signs `ε_i = ±1` and a scalar `λ`.
  The rest of Theorem 4.2 — Lemma H.1 and Proposition H.2 (the `GL₄(𝔽₂)` computation that the
  paper does in SageMath) — is proved in `Math/Invariants.lean` and `Math/ThetaChange.lean`
  (`thm42_of_thetaChange`).
* `nonvanishing`: the ten `[i]`-even adapted coordinates of an honestly computed null point
  are nonzero (genericity; `I₀ ≠ 0` is a special case).
* `weilQuadrics`: Lemma H.5(2): the quadrics `F₁, …, F₆` of Eq. (23) vanish at honestly
  computed theta null points. (Lemma H.5(1), the `[i]`-symmetry, is proved for the implementation:
  `Refine.Protocol.sharedCodomain_isSym`.)

`Test/Invariants.lean` evaluates `nonvanishing` and `weilQuadrics`, and the consequence
`J_MIKE(X_AB) = J_MIKE(X_BA)` of `commute` and `thetaChange`, on a known-answer vector.

Also outside the proved part, and checked only by the known-answer tests (`Test/KAT.lean`):

* the Costello–Hisil 4-isogeny formulas (`Impl.XOnly.fourIsogeny*`);
* the theta-model 2-isogeny, gluing and doubling formulas (`Impl.Theta`, `Impl.Gluing`);
* the torsion-basis and normalisation choices of `mike_py` (`Impl.Curve.torsionBasis`,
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
