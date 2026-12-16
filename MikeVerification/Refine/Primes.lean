import MikeVerification.Impl.Mike
import MikeVerification.Math.Params
import MikeVerification.Math.Primality
import MikeVerification.Refine.Protocol

/-!
# The concrete MIKE parameter sets

For each of the six parameter sets of `Impl.Mike` this file proves

* that `p = c · 2^f − 1` is prime, by the `N + 1` certificate of `Math.Primality` checked in the
  kernel (`decide +kernel`, no `native_decide`): the certificate is the base `t` of
  `α = (t + i)^(p−1)` and the factorisation of `c`;
* that the parameters satisfy the side conditions of `_root_.Params` (`Params` instances
  `fastI.params`, …) and `4 ≤ e`;
* correctness of MIKE with the primality hypothesis discharged (`mike_correct_fastI`, …).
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

/-! ### Correctness for the concrete parameter sets (no primality hypothesis) -/

section
variable {x y : ℕ}

theorem mike_correct_fastI {S} (M : MikeModel fastI S) (hx : M.valid x) (hy : M.valid y) :
    sharedSecret fastI x (keyGen fastI S y).1 = sharedSecret fastI y (keyGen fastI S x).1 ∧
      (sharedSecret fastI x (keyGen fastI S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_fastIII {S} (M : MikeModel fastIII S) (hx : M.valid x) (hy : M.valid y) :
    sharedSecret fastIII x (keyGen fastIII S y).1 = sharedSecret fastIII y (keyGen fastIII S x).1 ∧
      (sharedSecret fastIII x (keyGen fastIII S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_fastV {S} (M : MikeModel fastV S) (hx : M.valid x) (hy : M.valid y) :
    sharedSecret fastV x (keyGen fastV S y).1 = sharedSecret fastV y (keyGen fastV S x).1 ∧
      (sharedSecret fastV x (keyGen fastV S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_rigorousI {S} (M : MikeModel rigorousI S) (hx : M.valid x)
    (hy : M.valid y) :
    sharedSecret rigorousI x (keyGen rigorousI S y).1 = sharedSecret rigorousI y (keyGen rigorousI S x).1 ∧
      (sharedSecret rigorousI x (keyGen rigorousI S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_rigorousIII {S} (M : MikeModel rigorousIII S) (hx : M.valid x)
    (hy : M.valid y) :
    sharedSecret rigorousIII x (keyGen rigorousIII S y).1 = sharedSecret rigorousIII y (keyGen rigorousIII S x).1 ∧
      (sharedSecret rigorousIII x (keyGen rigorousIII S y).1).isSome :=
  mike_correct M (by decide) hx hy
theorem mike_correct_rigorousV {S} (M : MikeModel rigorousV S) (hx : M.valid x)
    (hy : M.valid y) :
    sharedSecret rigorousV x (keyGen rigorousV S y).1 = sharedSecret rigorousV y (keyGen rigorousV S x).1 ∧
      (sharedSecret rigorousV x (keyGen rigorousV S y).1).isSome :=
  mike_correct M (by decide) hx hy

end

end MikeVerification.Refine.Primes
