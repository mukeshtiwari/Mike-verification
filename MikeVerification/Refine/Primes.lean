import MikeVerification.Impl.Mike
import MikeVerification.Math.Params
import MikeVerification.Math.Primality
import MikeVerification.Refine.Protocol
import MikeVerification.Refine.Torsion
import MikeVerification.Refine.IsogenyChain
import MikeVerification.Refine.Normalise

/-!
# The concrete MIKE parameter sets

For each of the six parameter sets of `Impl.Mike` this file proves

* that `p = c · 2^f − 1` is prime, by the `N + 1` certificate of `Math.Primality` checked in the
  kernel (`decide +kernel`, no `native_decide`): the certificate is the base `t` of
  `α = (t + i)^(p−1)` and the factorisation of `c`;
* that the parameters satisfy the side conditions of `_root_.Params` (`Params` instances
  `fastI.params`, …) and `4 ≤ e`;
* correctness of MIKE with the primality hypothesis discharged (`mike_correct_fastI`, …);
* that `-1` is not a square mod `p` (instances), so that `𝔽_{p²} = 𝔽_p(i)` is a field and the
  results of `Refine.Torsion` apply with no hypothesis on the parameters (`setup_basis_fastI`,
  …: the basis `(P₀, Q₀)` returned by `setup` has order `2^{e+2}`);
* that the 4-isogeny chain of KeyGen is well defined for every valid secret key
  (`keyGen_chain_fastI`, …, from `Refine.IsogenyChain.publicKey_spec`), that the public key
  is the normalised Montgomery coefficient of its codomain (`publicKey_normalised_fastI`, …),
  that this codomain is that of an isogeny with kernel `⟨[4]K⟩` (`publicKey_isogeny_fastI`, …),
  and that it passes the canonical-key check of SharedSecret (`canonical_check_fastI`, …).
-/

namespace MikeVerification.Refine.Primes
open Impl.Mike Math.Primality Refine.Protocol

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

theorem fastI_prime : fastI.p.Prime :=
  show (633 * 2 ^ 308 - 1).Prime from
    prime_of_certOK (t := 6) (fuel := 400) [3, 211] (by norm_num) rfl (by norm_num)
      (by decide +kernel)

theorem fastIII_prime : fastIII.p.Prime :=
  show (593 * 2 ^ 474 - 1).Prime from
    prime_of_certOK (t := 15) (fuel := 500) [593] (by norm_num) rfl (by norm_num)
      (by decide +kernel)

theorem fastV_prime : fastV.p.Prime :=
  show (317 * 2 ^ 628 - 1).Prime from
    prime_of_certOK (t := 4) (fuel := 650) [317] (by norm_num) rfl (by norm_num)
      (by decide +kernel)

theorem rigorousI_prime : rigorousI.p.Prime :=
  show (117 * 2 ^ 374 - 1).Prime from
    prime_of_certOK (t := 2) (fuel := 400) [3, 3, 13] (by norm_num) rfl (by norm_num)
      (by decide +kernel)

theorem rigorousIII_prime : rigorousIII.p.Prime :=
  show (77 * 2 ^ 566 - 1).Prime from
    prime_of_certOK (t := 2) (fuel := 600) [7, 11] (by norm_num) rfl (by norm_num)
      (by decide +kernel)

theorem rigorousV_prime : rigorousV.p.Prime :=
  show (41 * 2 ^ 758 - 1).Prime from
    prime_of_certOK (t := 2) (fuel := 800) [41] (by norm_num) rfl (by norm_num)
      (by decide +kernel)

instance : Fact fastI.p.Prime := ⟨fastI_prime⟩
instance : Fact fastIII.p.Prime := ⟨fastIII_prime⟩
instance : Fact fastV.p.Prime := ⟨fastV_prime⟩
instance : Fact rigorousI.p.Prime := ⟨rigorousI_prime⟩
instance : Fact rigorousIII.p.Prime := ⟨rigorousIII_prime⟩
instance : Fact rigorousV.p.Prime := ⟨rigorousV_prime⟩

/-- An executable parameter set satisfying the side conditions of `_root_.Params`. -/
def _root_.MikeVerification.Impl.Mike.Prm.params (pr : Prm) (hp : pr.p.Prime) (hc : Odd pr.c) (hf : 3 ≤ pr.f)
    (he : pr.e + 2 ≤ pr.f) : _root_.Params where
  p := pr.p
  c := pr.c
  f := pr.f
  e := pr.e
  hp := hp
  hpc := by
    have : 1 ≤ pr.c * 2 ^ pr.f := Nat.one_le_iff_ne_zero.mpr (by
      have := hc.pos; positivity)
    simp only [Prm.p]; omega
  hc := hc
  hf := hf
  he := he

def fastIParams : _root_.Params := fastI.params fastI_prime (by decide) (by decide) (by decide)
def fastIIIParams : _root_.Params :=
  fastIII.params fastIII_prime (by decide) (by decide) (by decide)
def fastVParams : _root_.Params := fastV.params fastV_prime (by decide) (by decide) (by decide)
def rigorousIParams : _root_.Params :=
  rigorousI.params rigorousI_prime (by decide) (by decide) (by decide)
def rigorousIIIParams : _root_.Params :=
  rigorousIII.params rigorousIII_prime (by decide) (by decide) (by decide)
def rigorousVParams : _root_.Params :=
  rigorousV.params rigorousV_prime (by decide) (by decide) (by decide)

instance : Fact (¬ IsSquare (-1 : ZMod fastI.p)) :=
  ⟨fastIParams.not_isSquare_neg_one⟩
instance : Fact (¬ IsSquare (-1 : ZMod fastIII.p)) :=
  ⟨fastIIIParams.not_isSquare_neg_one⟩
instance : Fact (¬ IsSquare (-1 : ZMod fastV.p)) :=
  ⟨fastVParams.not_isSquare_neg_one⟩
instance : Fact (¬ IsSquare (-1 : ZMod rigorousI.p)) :=
  ⟨rigorousIParams.not_isSquare_neg_one⟩
instance : Fact (¬ IsSquare (-1 : ZMod rigorousIII.p)) :=
  ⟨rigorousIIIParams.not_isSquare_neg_one⟩
instance : Fact (¬ IsSquare (-1 : ZMod rigorousV.p)) :=
  ⟨rigorousVParams.not_isSquare_neg_one⟩

/-! ### The setup bases for the concrete parameter sets -/

section
open Refine.Torsion Refine.Curve

/-- For FastMIKE-I, whenever `setup` succeeds (it does: `Test/KAT.lean`), `(P₀, Q₀)` is a basis
of order `2^(e+2) = 2^230` in Mathlib's group `E_(M,0)(𝔽_(p²))`, with `Q₀` above `(0, 0)`. The
same statement holds for the other parameter sets, by the same one-line proof. -/
theorem setup_basis_fastI {S : Setup fastI.p} (h : setup fastI = some S) :
    ∃ P Q : (toW (Impl.Curve.montgomery S.A0)).toAffine.Point,
      ofPoint P = S.P0 ∧ ofPoint Q = S.Q0 ∧ IsBasis P Q 230 :=
  (setup_spec h).2
theorem setup_basis_fastIII {S : Setup fastIII.p} (h : setup fastIII = some S) :
    ∃ P Q : (toW (Impl.Curve.montgomery S.A0)).toAffine.Point,
      ofPoint P = S.P0 ∧ ofPoint Q = S.Q0 ∧ IsBasis P Q 342 :=
  (setup_spec h).2
theorem setup_basis_fastV {S : Setup fastV.p} (h : setup fastV = some S) :
    ∃ P Q : (toW (Impl.Curve.montgomery S.A0)).toAffine.Point,
      ofPoint P = S.P0 ∧ ofPoint Q = S.Q0 ∧ IsBasis P Q 454 :=
  (setup_spec h).2
theorem setup_basis_rigorousI {S : Setup rigorousI.p} (h : setup rigorousI = some S) :
    ∃ P Q : (toW (Impl.Curve.montgomery S.A0)).toAffine.Point,
      ofPoint P = S.P0 ∧ ofPoint Q = S.Q0 ∧ IsBasis P Q 374 :=
  (setup_spec h).2
theorem setup_basis_rigorousIII {S : Setup rigorousIII.p} (h : setup rigorousIII = some S) :
    ∃ P Q : (toW (Impl.Curve.montgomery S.A0)).toAffine.Point,
      ofPoint P = S.P0 ∧ ofPoint Q = S.Q0 ∧ IsBasis P Q 566 :=
  (setup_spec h).2
theorem setup_basis_rigorousV {S : Setup rigorousV.p} (h : setup rigorousV = some S) :
    ∃ P Q : (toW (Impl.Curve.montgomery S.A0)).toAffine.Point,
      ofPoint P = S.P0 ∧ ofPoint Q = S.Q0 ∧ IsBasis P Q 758 :=
  (setup_spec h).2

end

/-! ### The 4-isogeny chain of KeyGen for the concrete parameter sets -/

section
open Refine.IsogenyChain Refine.Normalise

theorem validSk_odd {pr : Impl.Mike.Prm} {x : ℕ} (hx : ValidSk pr x) : Odd x :=
  Nat.odd_iff.mpr (by have := hx.1; omega)

/-- For FastMIKE-I, whenever `setup` succeeds, KeyGen on a valid secret key `x` runs `e/2 = 114`
four-isogenies, each with a kernel of exact order 4 not above `(0, 0)`, and its public key is
`normalise` applied to a point of order 4 on the resulting elliptic curve (`KeyGenChain`). The
same statement holds for the other parameter sets. -/
theorem keyGen_chain_fastI {S : Setup fastI.p} (h : setup fastI = some S) {x : ℕ}
    (hx : ValidSk fastI x) : KeyGenChain fastI S x :=
  publicKey_spec h (by decide) (by decide) (validSk_odd hx)
theorem keyGen_chain_fastIII {S : Setup fastIII.p} (h : setup fastIII = some S) {x : ℕ}
    (hx : ValidSk fastIII x) : KeyGenChain fastIII S x :=
  publicKey_spec h (by decide) (by decide) (validSk_odd hx)
theorem keyGen_chain_fastV {S : Setup fastV.p} (h : setup fastV = some S) {x : ℕ}
    (hx : ValidSk fastV x) : KeyGenChain fastV S x :=
  publicKey_spec h (by decide) (by decide) (validSk_odd hx)
theorem keyGen_chain_rigorousI {S : Setup rigorousI.p} (h : setup rigorousI = some S) {x : ℕ}
    (hx : ValidSk rigorousI x) : KeyGenChain rigorousI S x :=
  publicKey_spec h (by decide) (by decide) (validSk_odd hx)
theorem keyGen_chain_rigorousIII {S : Setup rigorousIII.p} (h : setup rigorousIII = some S) {x : ℕ}
    (hx : ValidSk rigorousIII x) : KeyGenChain rigorousIII S x :=
  publicKey_spec h (by decide) (by decide) (validSk_odd hx)
theorem keyGen_chain_rigorousV {S : Setup rigorousV.p} (h : setup rigorousV = some S) {x : ℕ}
    (hx : ValidSk rigorousV x) : KeyGenChain rigorousV S x :=
  publicKey_spec h (by decide) (by decide) (validSk_odd hx)

/-- For FastMIKE-I, the public key of a valid secret key is the normalised Montgomery
coefficient of the codomain of the chain (`Refine.Normalise.IsNormalised`): it determines the
`j`-invariant of that curve up to conjugation, and nothing else. The same statement holds for
the other parameter sets. -/
theorem publicKey_normalised_fastI {S : Setup fastI.p} (h : setup fastI = some S) {x : ℕ}
    (hx : ValidSk fastI x) :
    IsNormalised (Math.Isogeny4.chain (fastI.e / 2) (S.A0, ((Impl.Curve.montgomery S.A0).add S.P0
      ((Impl.Curve.montgomery S.A0).smul x S.Q0)).x)).1 (publicKey fastI S x) :=
  publicKey_normalised h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_normalised_fastIII {S : Setup fastIII.p} (h : setup fastIII = some S) {x : ℕ}
    (hx : ValidSk fastIII x) :
    IsNormalised (Math.Isogeny4.chain (fastIII.e / 2) (S.A0, ((Impl.Curve.montgomery S.A0).add S.P0
      ((Impl.Curve.montgomery S.A0).smul x S.Q0)).x)).1 (publicKey fastIII S x) :=
  publicKey_normalised h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_normalised_fastV {S : Setup fastV.p} (h : setup fastV = some S) {x : ℕ}
    (hx : ValidSk fastV x) :
    IsNormalised (Math.Isogeny4.chain (fastV.e / 2) (S.A0, ((Impl.Curve.montgomery S.A0).add S.P0
      ((Impl.Curve.montgomery S.A0).smul x S.Q0)).x)).1 (publicKey fastV S x) :=
  publicKey_normalised h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_normalised_rigorousI {S : Setup rigorousI.p} (h : setup rigorousI = some S) {x : ℕ}
    (hx : ValidSk rigorousI x) :
    IsNormalised (Math.Isogeny4.chain (rigorousI.e / 2) (S.A0, ((Impl.Curve.montgomery S.A0).add S.P0
      ((Impl.Curve.montgomery S.A0).smul x S.Q0)).x)).1 (publicKey rigorousI S x) :=
  publicKey_normalised h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_normalised_rigorousIII {S : Setup rigorousIII.p} (h : setup rigorousIII = some S) {x : ℕ}
    (hx : ValidSk rigorousIII x) :
    IsNormalised (Math.Isogeny4.chain (rigorousIII.e / 2) (S.A0, ((Impl.Curve.montgomery S.A0).add S.P0
      ((Impl.Curve.montgomery S.A0).smul x S.Q0)).x)).1 (publicKey rigorousIII S x) :=
  publicKey_normalised h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_normalised_rigorousV {S : Setup rigorousV.p} (h : setup rigorousV = some S) {x : ℕ}
    (hx : ValidSk rigorousV x) :
    IsNormalised (Math.Isogeny4.chain (rigorousV.e / 2) (S.A0, ((Impl.Curve.montgomery S.A0).add S.P0
      ((Impl.Curve.montgomery S.A0).smul x S.Q0)).x)).1 (publicKey rigorousV S x) :=
  publicKey_normalised h (by decide) (by decide) (validSk_odd hx)

/-- For FastMIKE-I, KeyGen computes the normalised Montgomery coefficient of the codomain of an
isogeny with kernel `⟨[4]K⟩`, `K = P₀ + [x]Q₀` (`Refine.Normalise.publicKey_isogeny`). The same
statement holds for the other parameter sets. -/
theorem publicKey_isogeny_fastI {S : Setup fastI.p} (h : setup fastI = some S) {x : ℕ}
    (hx : ValidSk fastI x) :
    ∃ (K : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point) (A' : Impl.Fp2 fastI.p)
      (Ψ : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point →+
        (Math.Mont A').toAffine.Point),
      Refine.Curve.ofPoint K = (Impl.Curve.montgomery S.A0).add S.P0
        ((Impl.Curve.montgomery S.A0).smul x S.Q0) ∧
      addOrderOf K = 2 ^ (fastI.e + 2) ∧
      Ψ.ker = AddSubgroup.zmultiples ((4 : ℕ) • K) ∧
      (Math.Mont A').IsElliptic ∧ IsNormalised A' (publicKey fastI S x) :=
  publicKey_isogeny h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_isogeny_fastIII {S : Setup fastIII.p} (h : setup fastIII = some S) {x : ℕ}
    (hx : ValidSk fastIII x) :
    ∃ (K : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point) (A' : Impl.Fp2 fastIII.p)
      (Ψ : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point →+
        (Math.Mont A').toAffine.Point),
      Refine.Curve.ofPoint K = (Impl.Curve.montgomery S.A0).add S.P0
        ((Impl.Curve.montgomery S.A0).smul x S.Q0) ∧
      addOrderOf K = 2 ^ (fastIII.e + 2) ∧
      Ψ.ker = AddSubgroup.zmultiples ((4 : ℕ) • K) ∧
      (Math.Mont A').IsElliptic ∧ IsNormalised A' (publicKey fastIII S x) :=
  publicKey_isogeny h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_isogeny_fastV {S : Setup fastV.p} (h : setup fastV = some S) {x : ℕ}
    (hx : ValidSk fastV x) :
    ∃ (K : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point) (A' : Impl.Fp2 fastV.p)
      (Ψ : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point →+
        (Math.Mont A').toAffine.Point),
      Refine.Curve.ofPoint K = (Impl.Curve.montgomery S.A0).add S.P0
        ((Impl.Curve.montgomery S.A0).smul x S.Q0) ∧
      addOrderOf K = 2 ^ (fastV.e + 2) ∧
      Ψ.ker = AddSubgroup.zmultiples ((4 : ℕ) • K) ∧
      (Math.Mont A').IsElliptic ∧ IsNormalised A' (publicKey fastV S x) :=
  publicKey_isogeny h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_isogeny_rigorousI {S : Setup rigorousI.p} (h : setup rigorousI = some S) {x : ℕ}
    (hx : ValidSk rigorousI x) :
    ∃ (K : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point) (A' : Impl.Fp2 rigorousI.p)
      (Ψ : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point →+
        (Math.Mont A').toAffine.Point),
      Refine.Curve.ofPoint K = (Impl.Curve.montgomery S.A0).add S.P0
        ((Impl.Curve.montgomery S.A0).smul x S.Q0) ∧
      addOrderOf K = 2 ^ (rigorousI.e + 2) ∧
      Ψ.ker = AddSubgroup.zmultiples ((4 : ℕ) • K) ∧
      (Math.Mont A').IsElliptic ∧ IsNormalised A' (publicKey rigorousI S x) :=
  publicKey_isogeny h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_isogeny_rigorousIII {S : Setup rigorousIII.p} (h : setup rigorousIII = some S) {x : ℕ}
    (hx : ValidSk rigorousIII x) :
    ∃ (K : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point) (A' : Impl.Fp2 rigorousIII.p)
      (Ψ : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point →+
        (Math.Mont A').toAffine.Point),
      Refine.Curve.ofPoint K = (Impl.Curve.montgomery S.A0).add S.P0
        ((Impl.Curve.montgomery S.A0).smul x S.Q0) ∧
      addOrderOf K = 2 ^ (rigorousIII.e + 2) ∧
      Ψ.ker = AddSubgroup.zmultiples ((4 : ℕ) • K) ∧
      (Math.Mont A').IsElliptic ∧ IsNormalised A' (publicKey rigorousIII S x) :=
  publicKey_isogeny h (by decide) (by decide) (validSk_odd hx)
theorem publicKey_isogeny_rigorousV {S : Setup rigorousV.p} (h : setup rigorousV = some S) {x : ℕ}
    (hx : ValidSk rigorousV x) :
    ∃ (K : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point) (A' : Impl.Fp2 rigorousV.p)
      (Ψ : (Refine.Curve.toW (Impl.Curve.montgomery S.A0)).toAffine.Point →+
        (Math.Mont A').toAffine.Point),
      Refine.Curve.ofPoint K = (Impl.Curve.montgomery S.A0).add S.P0
        ((Impl.Curve.montgomery S.A0).smul x S.Q0) ∧
      addOrderOf K = 2 ^ (rigorousV.e + 2) ∧
      Ψ.ker = AddSubgroup.zmultiples ((4 : ℕ) • K) ∧
      (Math.Mont A').IsElliptic ∧ IsNormalised A' (publicKey rigorousV S x) :=
  publicKey_isogeny h (by decide) (by decide) (validSk_odd hx)

/-- For FastMIKE-I, the public key of a valid secret key passes the canonical-key check of
`sharedCodomain`, for any party `y` on whose input `kernelData` succeeds. The same statement
holds for the other parameter sets. -/
theorem canonical_check_fastI {S : Setup fastI.p} (h : setup fastI = some S) {x y : ℕ}
    (hx : ValidSk fastI x) {kd : KernelData fastI.p}
    (hk : kernelData fastI (Impl.Curve.montgomery (publicKey fastI S x)) y = some kd) :
    normalise (((Impl.Curve.montgomery (publicKey fastI S x)).dbl kd.sch.1).x, 1) =
      publicKey fastI S x :=
  canonical_check h (by decide) (by decide) (validSk_odd hx) hk
theorem canonical_check_fastIII {S : Setup fastIII.p} (h : setup fastIII = some S) {x y : ℕ}
    (hx : ValidSk fastIII x) {kd : KernelData fastIII.p}
    (hk : kernelData fastIII (Impl.Curve.montgomery (publicKey fastIII S x)) y = some kd) :
    normalise (((Impl.Curve.montgomery (publicKey fastIII S x)).dbl kd.sch.1).x, 1) =
      publicKey fastIII S x :=
  canonical_check h (by decide) (by decide) (validSk_odd hx) hk
theorem canonical_check_fastV {S : Setup fastV.p} (h : setup fastV = some S) {x y : ℕ}
    (hx : ValidSk fastV x) {kd : KernelData fastV.p}
    (hk : kernelData fastV (Impl.Curve.montgomery (publicKey fastV S x)) y = some kd) :
    normalise (((Impl.Curve.montgomery (publicKey fastV S x)).dbl kd.sch.1).x, 1) =
      publicKey fastV S x :=
  canonical_check h (by decide) (by decide) (validSk_odd hx) hk
theorem canonical_check_rigorousI {S : Setup rigorousI.p} (h : setup rigorousI = some S) {x y : ℕ}
    (hx : ValidSk rigorousI x) {kd : KernelData rigorousI.p}
    (hk : kernelData rigorousI (Impl.Curve.montgomery (publicKey rigorousI S x)) y = some kd) :
    normalise (((Impl.Curve.montgomery (publicKey rigorousI S x)).dbl kd.sch.1).x, 1) =
      publicKey rigorousI S x :=
  canonical_check h (by decide) (by decide) (validSk_odd hx) hk
theorem canonical_check_rigorousIII {S : Setup rigorousIII.p} (h : setup rigorousIII = some S) {x y : ℕ}
    (hx : ValidSk rigorousIII x) {kd : KernelData rigorousIII.p}
    (hk : kernelData rigorousIII (Impl.Curve.montgomery (publicKey rigorousIII S x)) y = some kd) :
    normalise (((Impl.Curve.montgomery (publicKey rigorousIII S x)).dbl kd.sch.1).x, 1) =
      publicKey rigorousIII S x :=
  canonical_check h (by decide) (by decide) (validSk_odd hx) hk
theorem canonical_check_rigorousV {S : Setup rigorousV.p} (h : setup rigorousV = some S) {x y : ℕ}
    (hx : ValidSk rigorousV x) {kd : KernelData rigorousV.p}
    (hk : kernelData rigorousV (Impl.Curve.montgomery (publicKey rigorousV S x)) y = some kd) :
    normalise (((Impl.Curve.montgomery (publicKey rigorousV S x)).dbl kd.sch.1).x, 1) =
      publicKey rigorousV S x :=
  canonical_check h (by decide) (by decide) (validSk_odd hx) hk

end

/-! ### Correctness for the concrete parameter sets (no primality hypothesis) -/

section
variable {x y : ℕ}

theorem mike_correct_fastI {S} (M : MikeModel fastI S) (hS : setup fastI = some S)
    (hx : ValidSk fastI x) (hy : ValidSk fastI y) :
    sharedSecret fastI x (keyGen fastI S y).1 = sharedSecret fastI y (keyGen fastI S x).1 ∧
      (sharedSecret fastI x (keyGen fastI S y).1).isSome :=
  mike_correct M hS (by decide) (by decide) hx hy
theorem mike_correct_fastIII {S} (M : MikeModel fastIII S) (hS : setup fastIII = some S)
    (hx : ValidSk fastIII x) (hy : ValidSk fastIII y) :
    sharedSecret fastIII x (keyGen fastIII S y).1 = sharedSecret fastIII y (keyGen fastIII S x).1 ∧
      (sharedSecret fastIII x (keyGen fastIII S y).1).isSome :=
  mike_correct M hS (by decide) (by decide) hx hy
theorem mike_correct_fastV {S} (M : MikeModel fastV S) (hS : setup fastV = some S)
    (hx : ValidSk fastV x) (hy : ValidSk fastV y) :
    sharedSecret fastV x (keyGen fastV S y).1 = sharedSecret fastV y (keyGen fastV S x).1 ∧
      (sharedSecret fastV x (keyGen fastV S y).1).isSome :=
  mike_correct M hS (by decide) (by decide) hx hy
theorem mike_correct_rigorousI {S} (M : MikeModel rigorousI S) (hS : setup rigorousI = some S)
    (hx : ValidSk rigorousI x) (hy : ValidSk rigorousI y) :
    sharedSecret rigorousI x (keyGen rigorousI S y).1 = sharedSecret rigorousI y (keyGen rigorousI S x).1 ∧
      (sharedSecret rigorousI x (keyGen rigorousI S y).1).isSome :=
  mike_correct M hS (by decide) (by decide) hx hy
theorem mike_correct_rigorousIII {S} (M : MikeModel rigorousIII S) (hS : setup rigorousIII = some S)
    (hx : ValidSk rigorousIII x) (hy : ValidSk rigorousIII y) :
    sharedSecret rigorousIII x (keyGen rigorousIII S y).1 = sharedSecret rigorousIII y (keyGen rigorousIII S x).1 ∧
      (sharedSecret rigorousIII x (keyGen rigorousIII S y).1).isSome :=
  mike_correct M hS (by decide) (by decide) hx hy
theorem mike_correct_rigorousV {S} (M : MikeModel rigorousV S) (hS : setup rigorousV = some S)
    (hx : ValidSk rigorousV x) (hy : ValidSk rigorousV y) :
    sharedSecret rigorousV x (keyGen rigorousV S y).1 = sharedSecret rigorousV y (keyGen rigorousV S x).1 ∧
      (sharedSecret rigorousV x (keyGen rigorousV S y).1).isSome :=
  mike_correct M hS (by decide) (by decide) hx hy

end

end MikeVerification.Refine.Primes
