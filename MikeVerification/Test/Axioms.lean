import MikeVerification.Refine.Protocol
import MikeVerification.Refine.XOnly
import MikeVerification.Refine.Normalise
import MikeVerification.Refine.Primes
import MikeVerification.Refine.ThetaChainProduct
import MikeVerification.Math.IsogenyChainHom

/-!
# Test: the headline theorems use no axioms beyond Lean's standard three

`#assert_std_axioms` fails the build, hence CI, if a listed theorem depends on any axiom other
than `propext`, `Classical.choice` and `Quot.sound`. In particular it rejects `sorryAx` and
`Lean.ofReduceBool` (`native_decide`).
-/

open Lean Elab Command in
/-- Fail unless every listed declaration depends only on the standard axioms. -/
elab "#assert_std_axioms " ids:ident+ : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwErrorAt id "{n} depends on the axiom {a}"

open MikeVerification in
#assert_std_axioms
  Refine.Protocol.mike_correct
  Refine.Protocol.mike_hashed_correct
  Refine.Protocol.sharedCodomain_isSome
  Refine.Protocol.sharedCodomain_isSym
  Refine.Normalise.publicKey_isogeny
  Refine.Normalise.publicKey_normalised
  Refine.XOnly.fourIsogeny_hom
  Math.Isogeny4.chain_hom
  Math.Isogeny4Hom.ker_iso4
  Math.Invariants.thm42_of_thetaChange
  Math.Invariants.imike_of_thetaChange
  Refine.Invariants.absoluteInvariants_congr_of_J
  Refine.Protocol.thm42
  Refine.Protocol.thetaChange_of_linear
  Math.Invariants.propH2
  Math.Theta1.double_rep
  Math.Theta1.iso_rep
  Math.Theta1.iso_eq_zero_iff
  Refine.ThetaProduct.double_rep4
  Refine.ThetaProduct.isogenyEval_rep4
  Refine.ThetaProduct.isogenyCodomain_prod
  Refine.ThetaProduct.ProdStruct.double_rep4
  Refine.ThetaProduct.Rep4.isogenyEval
  Refine.ThetaProduct.weilQuadrics_prod4
  Refine.ThetaProduct.kernel_cond_factor
  Refine.ThetaProduct.isogenyChain_prod
  Refine.ThetaProduct.isogenyChain_ofNull_prod
  Math.Theta1.kernel_cond
  Math.Theta1.kernel_cond_iff
  Math.Theta1.cond_of_two_nsmul
  Math.Theta1.ker_iso
  Math.Theta1.isoData_of_two_nsmul
  Math.Theta1.Chain.chain_hom
  Refine.ThetaProduct.Chain1.isogenyChain_eq
  Refine.ThetaProduct.isogenyChain_prod_hom
  Refine.ThetaProduct.isogenyChain_diag_hom
