import MikeVerification.Impl.Mike
import MikeVerification.Math.Params
import MikeVerification.Math.Primality
import MikeVerification.Refine.Protocol
import MikeVerification.Refine.Torsion
import MikeVerification.Refine.IsogenyChain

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
  (`keyGen_chain_fastI`, …, from `Refine.IsogenyChain.publicKey_spec`).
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
open Refine.IsogenyChain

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

end

/-! ### Correctness for the concrete parameter sets (no primality hypothesis) -/

section
variable {x y : ℕ}

theorem mike_correct_fastI {S} (M : MikeModel fastI S) (hx : ValidSk fastI x) (hy : ValidSk fastI y) :
    sharedSecret fastI x (keyGen fastI S y).1 = sharedSecret fastI y (keyGen fastI S x).1 ∧
      (sharedSecret fastI x (keyGen fastI S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_fastIII {S} (M : MikeModel fastIII S) (hx : ValidSk fastIII x) (hy : ValidSk fastIII y) :
    sharedSecret fastIII x (keyGen fastIII S y).1 = sharedSecret fastIII y (keyGen fastIII S x).1 ∧
      (sharedSecret fastIII x (keyGen fastIII S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_fastV {S} (M : MikeModel fastV S) (hx : ValidSk fastV x) (hy : ValidSk fastV y) :
    sharedSecret fastV x (keyGen fastV S y).1 = sharedSecret fastV y (keyGen fastV S x).1 ∧
      (sharedSecret fastV x (keyGen fastV S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_rigorousI {S} (M : MikeModel rigorousI S) (hx : ValidSk rigorousI x)
    (hy : ValidSk rigorousI y) :
    sharedSecret rigorousI x (keyGen rigorousI S y).1 = sharedSecret rigorousI y (keyGen rigorousI S x).1 ∧
      (sharedSecret rigorousI x (keyGen rigorousI S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_rigorousIII {S} (M : MikeModel rigorousIII S) (hx : ValidSk rigorousIII x)
    (hy : ValidSk rigorousIII y) :
    sharedSecret rigorousIII x (keyGen rigorousIII S y).1 = sharedSecret rigorousIII y (keyGen rigorousIII S x).1 ∧
      (sharedSecret rigorousIII x (keyGen rigorousIII S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_rigorousV {S} (M : MikeModel rigorousV S) (hx : ValidSk rigorousV x)
    (hy : ValidSk rigorousV y) :
    sharedSecret rigorousV x (keyGen rigorousV S y).1 = sharedSecret rigorousV y (keyGen rigorousV S x).1 ∧
      (sharedSecret rigorousV x (keyGen rigorousV S y).1).isSome :=
  mike_correct M (by decide) hx hy

end

end MikeVerification.Refine.Primes
