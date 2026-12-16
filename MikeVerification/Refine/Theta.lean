import MikeVerification.Impl.Theta
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Refinement: theta-coordinate primitives

Algebraic facts about the executable theta primitives of `Impl.Theta` that the paper uses
implicitly (Appendix E.1, §4.3):

* the dimension-2 and dimension-4 Hadamard transforms are the character sums
  `H(x)ᵢ = Σⱼ (-1)^⟨i|j⟩ xⱼ` (`P2.had_eq_spec`, `P4.had_eq_spec`) and square to `2^g`
  (`P2.had_had`, `P4.had_had`), so they are invertible projective maps when `2 ≠ 0`;
* `[i]`-symmetric points (Eq. (1), `x_{τ(j)} = x_j`) are exactly the images of `decompress`,
  `compress`/`decompress` are mutually inverse on them, and they are stable under `sq`, `mul`
  and the Hadamard transform; the fast compressed Hadamard transform `C4.had` agrees with the
  full one (`C4.decompress_had`);
* `C4.pseudoInv` is a projective inverse: `zᵢ · pseudoInv(z)ᵢ = ∏ⱼ zⱼ`.

What the 2-isogeny and doubling *formulas* compute is proved on products of elliptic curves
in `Refine/ThetaProduct.lean`. On other fourfolds (Theorem 4.1, [Dar25b]), and for the gluing,
it is not verified; they are exercised by the KATs in `Test/KAT.lean`. Their algebraic consistency
(`[i]`-equivariance, `[2]0 = 0`, doubling as two 2-isogeny steps, stability of Lemma H.5 under
the Hadamard transform) is in `Refine/ThetaIsogeny.lean`.
-/

set_option linter.unusedSectionVars false

namespace MikeVerification.Refine.Theta
open Impl.Theta

variable {F : Type*} [CommRing F]

/-! ### Dimension 2 -/

namespace P2


@[ext] theorem ext {P Q : P2 F} (hx : P.x = Q.x) (hy : P.y = Q.y) (hz : P.z = Q.z)
    (ht : P.t = Q.t) : P = Q := by
  cases P; cases Q; simp_all

/-- The dimension-2 Hadamard transform is `H(x)ᵢ = Σⱼ (-1)^⟨i|j⟩ xⱼ` with `x = θ₀₀, y = θ₁₀,
z = θ₀₁, t = θ₁₁`. -/
theorem had_eq_spec (P : P2 F) :
    P.had = ⟨P.x + P.y + P.z + P.t, P.x - P.y + P.z - P.t, P.x + P.y - P.z - P.t,
      P.x - P.y - P.z + P.t⟩ := by
  ext <;> simp only [Impl.Theta.P2.had] <;> ring

/-- `H ∘ H = 4`. -/
theorem had_had (P : P2 F) : P.had.had = ⟨4 * P.x, 4 * P.y, 4 * P.z, 4 * P.t⟩ := by
  ext <;> simp only [had_eq_spec] <;> ring

end P2

/-! ### Dimension 4 -/

/-- `⟨i | j⟩ mod 2` for `i, j ∈ Z₂⁴`. -/
def ip (i j : ℕ) : Bool :=
  let k := i &&& j
  (k.testBit 0 ^^ k.testBit 1) ^^ (k.testBit 2 ^^ k.testBit 3)

/-- The specification of the Hadamard transform on `Z₂⁴`. -/
def hadSpec (P : P4 F) : P4 F :=
  Vector.ofFn fun i : Fin 16 => ∑ j : Fin 16, if ip i j then -P[j] else P[j]

/-- The `[i]`-action on indices: the bit permutation `(0 3)(1 2)` of §4.3 Eq. (1), i.e. the
reversal of the 4-bit index. -/
def tau : Vector (Fin 16) 16 := #v[0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]

theorem tau_spec (j : Fin 16) :
    (tau[j] : ℕ) = (if (j : ℕ).testBit 3 then 1 else 0) + (if (j : ℕ).testBit 2 then 2 else 0) +
      (if (j : ℕ).testBit 1 then 4 else 0) + (if (j : ℕ).testBit 0 then 8 else 0) := by
  revert j; decide

/-- `[i]`-symmetric theta points. -/
def IsSym (P : P4 F) : Prop := ∀ j : Fin 16, P[tau[j]] = P[j]

namespace P4

theorem stage_get (k : ℕ) (P : P4 F) (j : ℕ) (hj : j < 16) :
    (P4.stage k P)[j] =
      if j &&& (1 <<< k) = 0 then P[j] + P[(j ^^^ (1 <<< k)) % 16]'(Nat.mod_lt _ (by decide))
      else P[(j ^^^ (1 <<< k)) % 16]'(Nat.mod_lt _ (by decide)) - P[j] := by
  simp [P4.stage]

/-! The butterfly implementation, coordinate by coordinate (signs `(-1)^popcount(i &&& j)`). -/

theorem had_get0 (P : P4 F) : (P4.had P)[0] =
    P[0] + P[1] + P[2] + P[3] + P[4] + P[5] + P[6] + P[7] + P[8] + P[9] + P[10] + P[11] + P[12] + P[13] + P[14] + P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get1 (P : P4 F) : (P4.had P)[1] =
    P[0] - P[1] + P[2] - P[3] + P[4] - P[5] + P[6] - P[7] + P[8] - P[9] + P[10] - P[11] + P[12] - P[13] + P[14] - P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get2 (P : P4 F) : (P4.had P)[2] =
    P[0] + P[1] - P[2] - P[3] + P[4] + P[5] - P[6] - P[7] + P[8] + P[9] - P[10] - P[11] + P[12] + P[13] - P[14] - P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get3 (P : P4 F) : (P4.had P)[3] =
    P[0] - P[1] - P[2] + P[3] + P[4] - P[5] - P[6] + P[7] + P[8] - P[9] - P[10] + P[11] + P[12] - P[13] - P[14] + P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get4 (P : P4 F) : (P4.had P)[4] =
    P[0] + P[1] + P[2] + P[3] - P[4] - P[5] - P[6] - P[7] + P[8] + P[9] + P[10] + P[11] - P[12] - P[13] - P[14] - P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get5 (P : P4 F) : (P4.had P)[5] =
    P[0] - P[1] + P[2] - P[3] - P[4] + P[5] - P[6] + P[7] + P[8] - P[9] + P[10] - P[11] - P[12] + P[13] - P[14] + P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get6 (P : P4 F) : (P4.had P)[6] =
    P[0] + P[1] - P[2] - P[3] - P[4] - P[5] + P[6] + P[7] + P[8] + P[9] - P[10] - P[11] - P[12] - P[13] + P[14] + P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get7 (P : P4 F) : (P4.had P)[7] =
    P[0] - P[1] - P[2] + P[3] - P[4] + P[5] + P[6] - P[7] + P[8] - P[9] - P[10] + P[11] - P[12] + P[13] + P[14] - P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get8 (P : P4 F) : (P4.had P)[8] =
    P[0] + P[1] + P[2] + P[3] + P[4] + P[5] + P[6] + P[7] - P[8] - P[9] - P[10] - P[11] - P[12] - P[13] - P[14] - P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get9 (P : P4 F) : (P4.had P)[9] =
    P[0] - P[1] + P[2] - P[3] + P[4] - P[5] + P[6] - P[7] - P[8] + P[9] - P[10] + P[11] - P[12] + P[13] - P[14] + P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get10 (P : P4 F) : (P4.had P)[10] =
    P[0] + P[1] - P[2] - P[3] + P[4] + P[5] - P[6] - P[7] - P[8] - P[9] + P[10] + P[11] - P[12] - P[13] + P[14] + P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get11 (P : P4 F) : (P4.had P)[11] =
    P[0] - P[1] - P[2] + P[3] + P[4] - P[5] - P[6] + P[7] - P[8] + P[9] + P[10] - P[11] - P[12] + P[13] + P[14] - P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get12 (P : P4 F) : (P4.had P)[12] =
    P[0] + P[1] + P[2] + P[3] - P[4] - P[5] - P[6] - P[7] - P[8] - P[9] - P[10] - P[11] + P[12] + P[13] + P[14] + P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get13 (P : P4 F) : (P4.had P)[13] =
    P[0] - P[1] + P[2] - P[3] - P[4] + P[5] - P[6] + P[7] - P[8] + P[9] - P[10] + P[11] + P[12] - P[13] + P[14] - P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get14 (P : P4 F) : (P4.had P)[14] =
    P[0] + P[1] - P[2] - P[3] - P[4] - P[5] + P[6] + P[7] - P[8] - P[9] + P[10] + P[11] + P[12] + P[13] - P[14] - P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

theorem had_get15 (P : P4 F) : (P4.had P)[15] =
    P[0] - P[1] - P[2] + P[3] - P[4] + P[5] + P[6] - P[7] - P[8] + P[9] + P[10] - P[11] + P[12] - P[13] - P[14] + P[15] := by
  simp only [P4.had, stage_get]; norm_num; ring

/-- The Hadamard transform is the character sum `H(x)ᵢ = Σⱼ (-1)^⟨i|j⟩ xⱼ`. -/
theorem had_eq_spec (P : P4 F) : P.had = hadSpec P := by
  ext i hi
  interval_cases i <;>
    simp only [had_get0, had_get1, had_get2, had_get3, had_get4, had_get5, had_get6, had_get7, had_get8, had_get9, had_get10, had_get11, had_get12, had_get13, had_get14, had_get15] <;>
    simp +decide [hadSpec, ip, Fin.sum_univ_succ] <;> ring

/-- `H ∘ H = 16`. -/
theorem had_had (P : P4 F) : P.had.had = P.map (16 * ·) := by
  ext i hi
  interval_cases i <;>
    simp only [had_get0, had_get1, had_get2, had_get3, had_get4, had_get5, had_get6, had_get7, had_get8, had_get9, had_get10, had_get11, had_get12, had_get13, had_get14, had_get15, Vector.getElem_map] <;> ring

end P4

namespace C4

@[simp] theorem decompress_get0 (v : C4 F) : (C4.decompress v)[0] = v[0] := rfl
@[simp] theorem decompress_get1 (v : C4 F) : (C4.decompress v)[1] = v[1] := rfl
@[simp] theorem decompress_get2 (v : C4 F) : (C4.decompress v)[2] = v[2] := rfl
@[simp] theorem decompress_get3 (v : C4 F) : (C4.decompress v)[3] = v[3] := rfl
@[simp] theorem decompress_get4 (v : C4 F) : (C4.decompress v)[4] = v[2] := rfl
@[simp] theorem decompress_get5 (v : C4 F) : (C4.decompress v)[5] = v[4] := rfl
@[simp] theorem decompress_get6 (v : C4 F) : (C4.decompress v)[6] = v[5] := rfl
@[simp] theorem decompress_get7 (v : C4 F) : (C4.decompress v)[7] = v[6] := rfl
@[simp] theorem decompress_get8 (v : C4 F) : (C4.decompress v)[8] = v[1] := rfl
@[simp] theorem decompress_get9 (v : C4 F) : (C4.decompress v)[9] = v[7] := rfl
@[simp] theorem decompress_get10 (v : C4 F) : (C4.decompress v)[10] = v[4] := rfl
@[simp] theorem decompress_get11 (v : C4 F) : (C4.decompress v)[11] = v[8] := rfl
@[simp] theorem decompress_get12 (v : C4 F) : (C4.decompress v)[12] = v[3] := rfl
@[simp] theorem decompress_get13 (v : C4 F) : (C4.decompress v)[13] = v[8] := rfl
@[simp] theorem decompress_get14 (v : C4 F) : (C4.decompress v)[14] = v[6] := rfl
@[simp] theorem decompress_get15 (v : C4 F) : (C4.decompress v)[15] = v[9] := rfl

/-! The fast compressed Hadamard transform, coordinate by coordinate. -/

theorem had_get0 (z : C4 F) : (C4.had z)[0] =
    z[0] + z[9] + (z[5] + z[7]) + (z[3] + z[4] + (z[3] + z[4])) +
      (z[1] + z[6] + (z[2] + z[8]) + (z[1] + z[6] + (z[2] + z[8]))) := rfl

theorem had_get1 (z : C4 F) : (C4.had z)[1] =
    z[0] - z[9] + (z[5] - z[7]) + (z[2] - z[8] + (z[2] - z[8])) := rfl

theorem had_get2 (z : C4 F) : (C4.had z)[2] =
    z[0] - z[9] - (z[5] - z[7]) + (z[1] - z[6] + (z[1] - z[6])) := rfl

theorem had_get3 (z : C4 F) : (C4.had z)[3] =
    z[0] + z[9] - (z[5] + z[7]) + (z[3] - z[4] + (z[3] - z[4])) := rfl

theorem had_get4 (z : C4 F) : (C4.had z)[4] =
    z[0] + z[9] - (z[5] + z[7]) - (z[3] - z[4] + (z[3] - z[4])) := rfl

theorem had_get5 (z : C4 F) : (C4.had z)[5] =
    z[0] + z[9] + (z[5] + z[7]) - (z[3] + z[4] + (z[3] + z[4])) +
      (z[1] + z[6] - (z[2] + z[8]) + (z[1] + z[6] - (z[2] + z[8]))) := rfl

theorem had_get6 (z : C4 F) : (C4.had z)[6] =
    z[0] - z[9] + (z[5] - z[7]) - (z[2] - z[8] + (z[2] - z[8])) := rfl

theorem had_get7 (z : C4 F) : (C4.had z)[7] =
    z[0] + z[9] + (z[5] + z[7]) - (z[3] + z[4] + (z[3] + z[4])) -
      (z[1] + z[6] - (z[2] + z[8]) + (z[1] + z[6] - (z[2] + z[8]))) := rfl

theorem had_get8 (z : C4 F) : (C4.had z)[8] =
    z[0] - z[9] - (z[5] - z[7]) - (z[1] - z[6] + (z[1] - z[6])) := rfl

theorem had_get9 (z : C4 F) : (C4.had z)[9] =
    z[0] + z[9] + (z[5] + z[7]) + (z[3] + z[4] + (z[3] + z[4])) -
      (z[1] + z[6] + (z[2] + z[8]) + (z[1] + z[6] + (z[2] + z[8]))) := rfl

/-- The fast compressed Hadamard transform agrees with the full one on symmetric points. -/
theorem decompress_had (z : C4 F) : C4.decompress (C4.had z) = P4.had (C4.decompress z) := by
  ext i hi
  interval_cases i
  · rw [decompress_get0, had_get0, P4.had_get0]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get1, had_get1, P4.had_get1]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get2, had_get2, P4.had_get2]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get3, had_get3, P4.had_get3]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get4, had_get2, P4.had_get4]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get5, had_get4, P4.had_get5]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get6, had_get5, P4.had_get6]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get7, had_get6, P4.had_get7]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get8, had_get1, P4.had_get8]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get9, had_get7, P4.had_get9]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get10, had_get4, P4.had_get10]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get11, had_get8, P4.had_get11]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get12, had_get3, P4.had_get12]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get13, had_get8, P4.had_get13]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get14, had_get6, P4.had_get14]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring
  · rw [decompress_get15, had_get9, P4.had_get15]; simp only [decompress_get0, decompress_get1, decompress_get2,
      decompress_get3, decompress_get4, decompress_get5, decompress_get6, decompress_get7,
      decompress_get8, decompress_get9, decompress_get10, decompress_get11, decompress_get12,
      decompress_get13, decompress_get14, decompress_get15]; ring

theorem compress_decompress (z : C4 F) : (C4.decompress z).compress = z := by
  ext i hi
  interval_cases i <;> simp [C4.decompress, P4.compress, P4.compIdx]

theorem decompress_isSym (z : C4 F) : IsSym (C4.decompress z) := by
  intro j
  fin_cases j <;> rfl

theorem decompress_compress {P : P4 F} (h : IsSym P) : C4.decompress P.compress = P := by
  ext i hi
  have h1 := h 1; have h2 := h 2; have h3 := h 3; have h5 := h 5; have h7 := h 7
  have h11 := h 11
  simp only [tau] at h1 h2 h3 h5 h7 h11
  norm_num at h1 h2 h3 h5 h7 h11
  interval_cases i <;> simp_all [C4.decompress, P4.compress, P4.compIdx]

theorem decompress_sq (z : C4 F) : C4.decompress (C4.sq z) = P4.sq (C4.decompress z) := by
  ext i hi
  interval_cases i <;> simp [C4.sq, C4.decompress, P4.sq]

/-- The Hadamard transform preserves `[i]`-symmetry. -/
theorem had_isSym (z : C4 F) : IsSym (P4.had (C4.decompress z)) := by
  rw [← decompress_had]; exact decompress_isSym _

/-- `pseudoInv` is a projective inverse. -/
theorem mul_pseudoInv (z : C4 F) (i : Fin 10) :
    z[i] * (C4.pseudoInv z)[i] = ∏ j : Fin 10, z[j] := by
  fin_cases i <;>
    simp [C4.pseudoInv, List.finRange, List.ofFn, Fin.foldr_succ, Fin.prod_univ_succ,
      List.filter] <;> ring

end C4

end MikeVerification.Refine.Theta

/-! ### The dimension-4 isogeny chain produces `[i]`-symmetric null points -/

namespace MikeVerification.Refine.Theta
open Impl.Theta

variable {F : Type*} [CommRing F]

theorem ofInvDual_isSym (I : P4 F) : IsSym (Struct4.ofInvDual I).null :=
  C4.decompress_isSym _

theorem fill1_ne_nil (S : Struct4 F) :
    ∀ (fuel : ℕ) (s : List ((P4 F × P4 F) × ℕ)), s ≠ [] → fill1 S fuel s ≠ []
  | 0, _, h => h
  | fuel + 1, s, h => by
    match s, h with
    | [], h => exact absurd rfl h
    | ((K₁, K₂), o) :: rest, _ =>
      simp only [fill1]
      split_ifs
      · exact List.cons_ne_nil _ _
      · exact fill1_ne_nil S fuel _ (List.cons_ne_nil _ _)

theorem chainStep_isSym (e : ℕ) (st : Struct4 F × List ((P4 F × P4 F) × ℕ))
    (h : st.2 ≠ [] ∨ IsSym st.1.null) : IsSym (chainStep e st).1.null := by
  obtain ⟨S, s⟩ := st
  simp only [chainStep]
  split
  · rename_i hnil
    rcases h with h | h
    · exact absurd hnil (fill1_ne_nil S _ _ h)
    · exact h
  · exact ofInvDual_isSym _

theorem foldl_chainStep_isSym (e : ℕ) :
    ∀ (l : List ℕ) (st : Struct4 F × List ((P4 F × P4 F) × ℕ)), IsSym st.1.null →
      IsSym (l.foldl (fun st _ => chainStep e st) st).1.null
  | [], _, h => h
  | _ :: l, st, h => foldl_chainStep_isSym e l _ (chainStep_isSym e st (Or.inr h))

/-- A chain of at least one step has an `[i]`-symmetric null point (Lemma H.5(1) for the
computed codomain). -/
theorem isogenyChain_isSym (S : Struct4 F) (T : P4 F × P4 F) (n : ℕ) :
    IsSym (isogenyChain S T (n + 1)).null := by
  simp only [isogenyChain, List.range_succ_eq_map, List.foldl_cons]
  exact foldl_chainStep_isSym _ _ _ (chainStep_isSym _ _ (Or.inl (List.cons_ne_nil _ _)))

end MikeVerification.Refine.Theta
