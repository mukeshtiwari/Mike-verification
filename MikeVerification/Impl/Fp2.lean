import MikeVerification.Math.Fp2

/-!
# Executable `𝔽_{p²}`

`𝔽_{p²} = 𝔽_p(i)`, `i² = -1`, as pairs `(re, im)` of `ZMod p` with explicit formulas,
including a computable inverse `(a + b i)⁻¹ = (a - b i) / (a² + b²)`.
This is the computable twin of `Params.Fp2`; see `MikeVerification.Refine.Fp2.toMath`.

The type is indexed by the bare modulus `p : ℕ` (no primality proof), so that it can be
instantiated at the real MIKE primes, whose primality we do not prove. The `Field` instance
needs `Fact p.Prime` and `Fact (¬ IsSquare (-1 : ZMod p))`, both available for `P.p` when
`P : Params`.

Besides the ring operations this file provides the auxiliary arithmetic used by the protocol:
binary exponentiation, Legendre symbol / square roots in `𝔽_p` and `𝔽_{p²}` (for
`p ≡ 3 mod 4`), and the comparison key used to normalise public keys.
-/

namespace MikeVerification.Impl

/-! ### Helpers on `𝔽_p = ZMod p` -/

namespace Fp
variable {p : ℕ}

/-- Euler's criterion: `a` is a square in `𝔽_p` iff `a = 0` or `a^((p-1)/2) = 1`.
(`ZMod` exponentiation is binary, see `Mathlib.Data.ZMod.Defs`.) -/
def isSquare (a : ZMod p) : Bool := a == 0 || a ^ ((p - 1) / 2) == 1

/-- Candidate square root for `p ≡ 3 mod 4`: `a^((p+1)/4)`. It is a root iff `isSquare a`. -/
def sqrtCand (a : ZMod p) : ZMod p := a ^ ((p + 1) / 4)

end Fp

/-! ### `𝔽_{p²}` -/

/-- `𝔽_{p²}` as pairs `⟨re, im⟩` standing for `re + im · i`, `i² = -1`. -/
@[ext]
structure Fp2 (p : ℕ) where
  re : ZMod p
  im : ZMod p
deriving DecidableEq, Repr

namespace Fp2
variable {p : ℕ}

instance : Zero (Fp2 p) := ⟨⟨0, 0⟩⟩
instance : One (Fp2 p) := ⟨⟨1, 0⟩⟩
instance : Add (Fp2 p) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (Fp2 p) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (Fp2 p) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (Fp2 p) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : NatCast (Fp2 p) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Fp2 p) := ⟨fun n => ⟨n, 0⟩⟩
instance : Inhabited (Fp2 p) := ⟨0⟩

/-- The norm `𝔽_{p²} → 𝔽_p`, `a + b i ↦ a² + b²`. -/
def nrm (x : Fp2 p) : ZMod p := x.re * x.re + x.im * x.im

/-- `(a + b i)⁻¹ = (a - b i) / (a² + b²)`, using the computable inverse of `ZMod p`. -/
instance : Inv (Fp2 p) := ⟨fun x => ⟨x.re * (nrm x)⁻¹, -(x.im * (nrm x)⁻¹)⟩⟩

instance : Div (Fp2 p) := ⟨fun x y => x * y⁻¹⟩

/-- Conjugation `a + b i ↦ a - b i`, i.e. the Frobenius `x ↦ x^p`. -/
def conj (x : Fp2 p) : Fp2 p := ⟨x.re, -x.im⟩

/-- `i`. -/
def i : Fp2 p := ⟨0, 1⟩

/-- The embedding `𝔽_p → 𝔽_{p²}`. -/
def ofFp (a : ZMod p) : Fp2 p := ⟨a, 0⟩

@[simp] theorem re_zero : (0 : Fp2 p).re = 0 := rfl
@[simp] theorem im_zero : (0 : Fp2 p).im = 0 := rfl
@[simp] theorem re_one : (1 : Fp2 p).re = 1 := rfl
@[simp] theorem im_one : (1 : Fp2 p).im = 0 := rfl
@[simp] theorem re_add (x y : Fp2 p) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : Fp2 p) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_neg (x : Fp2 p) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : Fp2 p) : (-x).im = -x.im := rfl
@[simp] theorem re_sub (x y : Fp2 p) : (x - y).re = x.re - y.re := rfl
@[simp] theorem im_sub (x y : Fp2 p) : (x - y).im = x.im - y.im := rfl
@[simp] theorem re_mul (x y : Fp2 p) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem im_mul (x y : Fp2 p) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem re_natCast (n : ℕ) : (n : Fp2 p).re = n := rfl
@[simp] theorem im_natCast (n : ℕ) : (n : Fp2 p).im = 0 := rfl
@[simp] theorem re_intCast (n : ℤ) : (n : Fp2 p).re = n := rfl
@[simp] theorem im_intCast (n : ℤ) : (n : Fp2 p).im = 0 := rfl
@[simp] theorem re_inv (x : Fp2 p) : (x⁻¹).re = x.re * (nrm x)⁻¹ := rfl
@[simp] theorem im_inv (x : Fp2 p) : (x⁻¹).im = -(x.im * (nrm x)⁻¹) := rfl
@[simp] theorem re_conj (x : Fp2 p) : (conj x).re = x.re := rfl
@[simp] theorem im_conj (x : Fp2 p) : (conj x).im = -x.im := rfl
@[simp] theorem re_i : (i : Fp2 p).re = 0 := rfl
@[simp] theorem im_i : (i : Fp2 p).im = 1 := rfl
@[simp] theorem re_ofFp (a : ZMod p) : (ofFp a).re = a := rfl
@[simp] theorem im_ofFp (a : ZMod p) : (ofFp a).im = 0 := rfl
theorem div_def (x y : Fp2 p) : x / y = x * y⁻¹ := rfl

instance : CommRing (Fp2 p) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.cast_negSucc]
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem i_mul_i : (i : Fp2 p) * i = -1 := by
  ext <;> simp

theorem conj_mul_self (x : Fp2 p) : x * conj x = ⟨nrm x, 0⟩ := by
  ext <;> simp only [re_mul, im_mul, re_conj, im_conj, nrm] <;> ring

@[simp] theorem re_ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Fp2 p).re = OfNat.ofNat n :=
  rfl
@[simp] theorem im_ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Fp2 p).im = 0 := rfl

/-! ### The field structure (needs `p` prime with `-1` a non-square) -/

section Field
variable [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))]

/-- The norm vanishes only at `0`, because `-1` is not a square in `𝔽_p`. -/
theorem nrm_eq_zero_iff (x : Fp2 p) : nrm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rcases eq_or_ne x.im 0 with him | him
    · have hre : x.re = 0 := by simpa [nrm, him] using h
      exact hx (Fp2.ext hre him)
    · apply (Fact.out : ¬ IsSquare (-1 : ZMod p))
      refine ⟨x.re / x.im, ?_⟩
      rw [div_mul_div_comm, eq_comm, div_eq_iff (mul_ne_zero him him)]
      unfold nrm at h
      linear_combination h
  · rintro rfl; simp [nrm]

theorem nrm_ne_zero {x : Fp2 p} (hx : x ≠ 0) : nrm x ≠ 0 :=
  mt (nrm_eq_zero_iff x).mp hx

/-- `𝔽_{p²}` is a field, with the *computable* inverse above. -/
instance instField : Field (Fp2 p) :=
  { (inferInstance : CommRing (Fp2 p)) with
    inv := Inv.inv
    div := (· / ·)
    div_eq_mul_inv := fun _ _ => rfl
    exists_pair_ne := ⟨0, 1, fun h => by simpa using congrArg Fp2.re h⟩
    mul_inv_cancel := fun x hx => by
      have hd := nrm_ne_zero hx
      ext
      · show x.re * (x.re * (nrm x)⁻¹) - x.im * (-(x.im * (nrm x)⁻¹)) = 1
        rw [show x.re * (x.re * (nrm x)⁻¹) - x.im * (-(x.im * (nrm x)⁻¹))
              = nrm x * (nrm x)⁻¹ by unfold nrm; ring, mul_inv_cancel₀ hd]
      · show x.re * (-(x.im * (nrm x)⁻¹)) + x.im * (x.re * (nrm x)⁻¹) = 0
        ring
    inv_zero := by ext <;> simp
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

end Field

/-! ### Exponentiation, square roots, ordering -/

/-- Binary exponentiation (Mathlib's `npowBinRec`); equals `x ^ n`, see `pow_eq`. -/
def pow (x : Fp2 p) (n : ℕ) : Fp2 p := npowBinRec n x

theorem pow_eq (x : Fp2 p) (n : ℕ) : pow x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, npowBinRec_succ, ← pow, ih, pow_succ]

/-- `x` is a square in `𝔽_{p²}` iff its norm is a square in `𝔽_p` (for odd `p`). -/
def isSquare (x : Fp2 p) : Bool := Fp.isSquare (nrm x)

/-- A square root in `𝔽_{p²}` for `p ≡ 3 mod 4` (Adj–Rodríguez-Henríquez, Alg. 9), checked:
returns `none` when `x` is not a square. -/
def sqrt? (x : Fp2 p) : Option (Fp2 p) :=
  let a1 := pow x ((p - 3) / 4)
  let α := a1 * (a1 * x)
  let x0 := a1 * x
  let r := if α = -1 then i * x0 else pow (1 + α) ((p - 1) / 2) * x0
  if r * r = x then some r else none

/-- `x ∈ 𝔽_p`. -/
def isFp (x : Fp2 p) : Bool := x.im == 0

/-- The key ordering public keys: `(im, re)` as integers (the reference implementation encodes
`re ‖ im` little-endian and compares as one integer). -/
def key (x : Fp2 p) : ℕ × ℕ := (x.im.val, x.re.val)

/-- `x` is lexicographically below `y` w.r.t. `key`. -/
def keyLt (x y : Fp2 p) : Bool :=
  x.im.val < y.im.val || (x.im.val == y.im.val && x.re.val < y.re.val)

/-- Largest element of a nonempty list w.r.t. `key`. -/
def keyMax (d : Fp2 p) : List (Fp2 p) → Fp2 p
  | [] => d
  | x :: xs => let m := keyMax x xs; if keyLt m d then d else m

end Fp2
end MikeVerification.Impl
