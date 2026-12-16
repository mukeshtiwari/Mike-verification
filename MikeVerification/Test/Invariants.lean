import MikeVerification.Impl.Mike
import MikeVerification.Refine.Invariants
import MikeVerification.Math.ThetaChange

/-!
# Numerical checks of the hypotheses behind `Refine.Protocol.mike_correct`

On the FastMIKE-I known-answer vector, for the codomain theta structures computed by both
parties, we check by evaluation:

* Lemma H.5 (`NullRel`): the `[i]`-symmetry (proved in general, `sharedCodomain_isSym`) and
  the quadrics `F₁, …, F₆` (the hypothesis `MikeModel.weilQuadrics`) hold at the computed
  theta null point;
* the `[i]`-adapted coordinates (Corollary G.3) vanish at the odd indices and are nonzero at
  the even ones (the hypothesis `MikeModel.nonvanishing`), and Lemma H.1 holds numerically;
* `I₀ ≠ 0` and the normalisation `J₁ = 3 I₀` of Algorithm 3;
* `specialModuli = (2 I_k / I₀)ₖ` with `I_MIKE` evaluated directly from Definition 4.2
  (an instance of the theorem `Refine.Invariants.specialModuli_eq`);
* both parties' `J_MIKE` agree in `P(1,2,3,4,5)` (rescaling by `λ = I₀' / I₀`).

We also check that the 72 elements of `S_MIKE` (`smikeList`) fix `0`.
-/

namespace MikeVerification.Test.Invariants
open MikeVerification Impl Mike Theta Math.Invariants Refine.Invariants SHA3

/-- `NullRel` as a Boolean. -/
def nullRelB {F : Type*} [CommRing F] [DecidableEq F] (a : Fin 16 → F) : Bool :=
  a 1 == a 8 && a 2 == a 4 && a 3 == a 12 && a 5 == a 10 && a 7 == a 14 && a 11 == a 13 &&
  -a 0 * a 6 + a 2 * a 4 - a 9 * a 15 + a 11 * a 13 == 0 &&
  -a 1 * a 7 + a 3 * a 5 - a 8 * a 14 + a 10 * a 12 == 0 &&
  -a 0 * a 15 + a 3 * a 12 + a 5 * a 10 - a 6 * a 9 == 0 &&
  -a 1 * a 14 + a 2 * a 13 + a 4 * a 11 - a 7 * a 8 == 0 &&
  -a 0 * a 9 + a 1 * a 8 - a 6 * a 15 + a 7 * a 14 == 0 &&
  -a 2 * a 11 + a 3 * a 10 - a 4 * a 13 + a 5 * a 12 == 0

/-- Proposition G.3, `MikeModel.nonvanishing` and Lemma H.1 on the adapted coordinates. -/
def adaptedChecks {p : ℕ} (T : Struct4 (ZMod p)) : Bool :=
  let b := adapted (nullFn T)
  oddList.all (fun j => b j == 0) &&
    (List.finRange 16).all (fun j => decide (j ∈ oddList) || b j != 0) &&
    (List.finRange 10).all fun k => IMIKE (nullFn T) k == b (ilab k) ^ 2

/-- All per-codomain checks. -/
def checkCodomain {p : ℕ} (T : Struct4 (ZMod p)) : Bool :=
  let I := IMIKE (nullFn T)
  let J1 := (List.finRange 10).tail.foldl (fun s i => s + I i) 0
  nullRelB (nullFn T) && adaptedChecks T && I 0 != 0 && J1 == 3 * I 0 &&
    (specialModuli T).toList ==
      (List.finRange 9).map fun k => 2 * I k.succ * (I 0)⁻¹

def jVec {p : ℕ} (T : Struct4 (ZMod p)) : List (ZMod p) :=
  (List.range 5).map fun k => (List.finRange 10).tail.foldl (fun s i => s + IMIKE (nullFn T) i ^ (k + 1)) 0

/-- `J_MIKE(X_AB) = J_MIKE(X_BA)` in `P(1,2,3,4,5)`, with explicit `λ = I₀(B) / I₀(A)`. -/
def sameJ {p : ℕ} (TA TB : Struct4 (ZMod p)) : Bool :=
  let l := IMIKE (nullFn TB) 0 * (IMIKE (nullFn TA) 0)⁻¹
  (List.zip (List.range 5) (List.zip (jVec TA) (jVec TB))).all fun (k, a, b) => l ^ (k + 1) * a == b

def skA : String := "93618fe99a8f9420497b246f735b27a019078a9d3ca6b2a001aec0b900"
def pkA : String :=
  "4ede652ebcb53e5e68ae9feb567c182b202513a02cbed83494fa835a0b758965df7f4f2fb4231b2099a2bc2787171e05fa828f8d07190db56e3b694bfa1d90b5c8e98a1208be7739b15e8f6fb446bf26"
def skB : String := "437288916b4987cf94111f1585c656989e09241f57a3fe50476ff1c107"
def pkB : String :=
  "b0fe4bd0ddef813387052ef05068eeecef5494927f8af029bce218d1fe33c3de1267a16099f3241ca1959017af134d7efeb1719d816e2c91b61ced0b9869a2f9e3ae10c16da2d669640fe82bec679826"

def codomain (pr : Prm) (sk pk : String) : Option (Struct4 (ZMod pr.p)) :=
  sharedCodomain pr (decodeSk (ofHex sk)) (decodePk pr (ofHex pk))

/-- Both parties' codomains satisfy the checks and have the same `J_MIKE`. -/
def checkPair (pr : Prm) (skA pkA skB pkB : String) : Bool :=
  match codomain pr skA pkB, codomain pr skB pkA with
  | some TA, some TB => checkCodomain TA && checkCodomain TB && sameJ TA TB
  | _, _ => false

#guard checkPair fastI skA pkA skB pkB

/-! ### `S_MIKE` -/

#guard smikeList.length == 72
#guard smikeList.all fun σ => σ 0 == 0

end MikeVerification.Test.Invariants
