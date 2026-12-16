import MikeVerification.Impl.Fp2

/-!
# Executable elliptic-curve arithmetic over `𝔽_{p²}`

Curves `y² = x³ + a₂ x² + a₄ x` over `𝔽_{p²}`: this covers the curve `E₀' : y² = x³ - x` of the
*Notations* paragraph and the Montgomery curves `y² = x³ + A x² + x` used for public keys (§4.1).

Points are affine (`Pt.zero` is the point at infinity). The addition law is written with exactly
the slope and coordinate formulas of Mathlib's `WeierstrassCurve.Affine` (with
`a₁ = a₃ = a₆ = 0`), so that `MikeVerification.Refine.Curve` can show that it *is* Mathlib's
group law.

Also here: scalar multiplication, `lift_x`, the halving used to build the starting basis, and
the deterministic `2^e`-torsion basis of [AAA+26, Alg. 4.94] used in `SharedSecret`.
-/

namespace MikeVerification.Impl

/-- A curve `y² = x³ + a₂ x² + a₄ x` over a ring `K` (in practice `K = 𝔽_{p²}`). -/
structure Curve (K : Type*) where
  a₂ : K
  a₄ : K

/-- Affine points of a curve, plus the point at infinity. -/
inductive Pt (K : Type*)
  | zero
  | some (x y : K)
deriving DecidableEq, Repr

namespace Pt
variable {K : Type*}

instance : Inhabited (Pt K) := ⟨.zero⟩

/-- `x`-coordinate (`0` at infinity, as in the reference implementation's projective `(0:1:0)`). -/
def x [Zero K] : Pt K → K
  | .zero => 0
  | .some x _ => x

/-- `y`-coordinate (`1` at infinity). -/
def y [One K] : Pt K → K
  | .zero => 1
  | .some _ y => y

def isZero : Pt K → Bool
  | .zero => true
  | .some _ _ => false

/-- Negation `(x, y) ↦ (x, -y)` (the same on every curve `y² = x³ + a₂x² + a₄x`). -/
def neg [Neg K] : Pt K → Pt K
  | .zero => .zero
  | .some x y => .some x (-y)

end Pt

namespace Curve
variable {K : Type*} [CommRing K] [Inv K] [DecidableEq K] (E : Curve K)

/-- The Montgomery curve `y² = x³ + A x² + x`. -/
def montgomery (A : K) : Curve K := ⟨A, 1⟩

/-- The right-hand side `x³ + a₂ x² + a₄ x`. -/
def rhs (x : K) : K := x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x

/-- `(x, y)` lies on the curve. -/
def onCurve : Pt K → Prop
  | .zero => True
  | .some x y => y ^ 2 = E.rhs x

instance : DecidablePred E.onCurve := fun P => by
  cases P <;> unfold onCurve <;> infer_instance

/-- The slope of the line through two points (Mathlib's `WeierstrassCurve.Affine.slope`). -/
def slope (x₁ x₂ y₁ y₂ : K) : K :=
  if x₁ = x₂ then
    if y₁ = -y₂ then 0 else (3 * x₁ ^ 2 + 2 * E.a₂ * x₁ + E.a₄) * (y₁ - -y₁)⁻¹
  else (y₁ - y₂) * (x₁ - x₂)⁻¹

/-- Mathlib's `addX`. -/
def addX (x₁ x₂ ℓ : K) : K := ℓ ^ 2 - E.a₂ - x₁ - x₂

/-- Mathlib's `addY`, i.e. `negY (addX ..) (negAddY ..)`. -/
def addY (x₁ x₂ y₁ ℓ : K) : K := -(ℓ * (E.addX x₁ x₂ ℓ - x₁) + y₁)

/-- The group law. -/
def add : Pt K → Pt K → Pt K
  | .zero, Q => Q
  | .some x₁ y₁, .zero => .some x₁ y₁
  | .some x₁ y₁, .some x₂ y₂ =>
    if x₁ = x₂ ∧ y₁ = -y₂ then .zero
    else
      let ℓ := E.slope x₁ x₂ y₁ y₂
      .some (E.addX x₁ x₂ ℓ) (E.addY x₁ x₂ y₁ ℓ)

def sub (P Q : Pt K) : Pt K := E.add P Q.neg

def dbl (P : Pt K) : Pt K := E.add P P

/-- `[n] P` by double-and-add. -/
def smul (n : ℕ) (P : Pt K) : Pt K :=
  if h : n = 0 then .zero
  else
    let Q := smul (n / 2) (E.dbl P)
    if n % 2 = 1 then E.add Q P else Q
termination_by n
decreasing_by omega

/-- `[2^n] P`. -/
def dblIter : ℕ → Pt K → Pt K
  | 0, P => P
  | n + 1, P => dblIter n (E.dbl P)

/-- `[n] P` for an integer `n`. -/
def zsmul (n : ℤ) (P : Pt K) : Pt K :=
  if 0 ≤ n then E.smul n.toNat P else (E.smul (-n).toNat P).neg

end Curve

/-! ### Curves over `𝔽_{p²}`: square roots -/

namespace Curve
variable {p : ℕ} (E : Curve (Fp2 p))

/-- `x` is the abscissa of a point over `𝔽_{p²}`. -/
def isXCoord (x : Fp2 p) : Bool := Fp2.isSquare (E.rhs x)

/-- A point with abscissa `x`, if there is one (`lift_x`). -/
def liftX (x : Fp2 p) : Option (Pt (Fp2 p)) :=
  (Fp2.sqrt? (E.rhs x)).map fun y => .some x y

/-- Points `R` with `[2] R = P`, for `P = (x₀, y₀)` on a curve `y² = x (x - e₂) (x - e₃)`
whose `2`-torsion abscissae are `0, e₂, e₃`.

If `x₀ - eᵢ = rᵢ²` then the halves of `P` have abscissa `x₀ + r₁r₂ + r₁r₃ + r₂r₃` for suitable
signs; we try all signs and both ordinates and keep the genuine halves. -/
def halves (e₂ e₃ : Fp2 p) (P : Pt (Fp2 p)) : List (Pt (Fp2 p)) :=
  match P with
  | .zero => []
  | .some x₀ _ =>
    match Fp2.sqrt? x₀, Fp2.sqrt? (x₀ - e₂), Fp2.sqrt? (x₀ - e₃) with
    | some r₁, some r₂, some r₃ =>
      let xs := [(r₁, r₂, r₃), (r₁, r₂, -r₃), (r₁, -r₂, r₃), (r₁, -r₂, -r₃)].map
        fun (a, b, c) => x₀ + a * b + a * c + b * c
      xs.flatMap fun x =>
        match Fp2.sqrt? (E.rhs x) with
        | some y => [Pt.some x y, Pt.some x (-y)].filter fun R => E.dbl R = P
        | none => []
    | _, _, _ => []

end Curve

/-! ### The deterministic torsion basis of `SharedSecret` (Alg. 2, line 4) -/

namespace Curve
variable {p : ℕ}

/-- Search for `x_P = -A / (1 + h i)` with `1 + h²` a non-square in `𝔽_p` (`A` a square). -/
def fullEvenFromNqr (E : Curve (Fp2 p)) : ℕ → ℕ → Option (Pt (Fp2 p))
  | 0, _ => none
  | fuel + 1, h =>
    if !Fp.isSquare (1 + (h : ZMod p) ^ 2) then
      let xP := -E.a₂ / ⟨1, (h : ZMod p)⟩
      if E.isXCoord xP then E.liftX xP else fullEvenFromNqr E fuel (h + 1)
    else fullEvenFromNqr E fuel (h + 1)

/-- Search for `x_P = k A`, `k = 1, 2, …` (`A` a non-square). -/
def fullEvenFromA (E : Curve (Fp2 p)) : ℕ → ℕ → Option (Pt (Fp2 p))
  | 0, _ => none
  | fuel + 1, k =>
    let xP := (k : Fp2 p) * E.a₂
    if E.isXCoord xP then E.liftX xP else fullEvenFromA E fuel (k + 1)

/-- A basis `⟨P, Q⟩ = E[2^n]` of the Montgomery curve `E` with `Q` above `(0, 0)`
(SQIsign spec Alg. 2.1, as in `mike_py`'s `torsion_basis`); `none` if a check fails. -/
def torsionBasis (E : Curve (Fp2 p)) (n : ℕ) : Option (Pt (Fp2 p) × Pt (Fp2 p)) := do
  let A := E.a₂
  if A = 0 then none
  let P ← if Fp2.isSquare A then fullEvenFromNqr E 1000 1 else fullEvenFromA E 1000 1
  let Q ← E.liftX (-(P.x + A))
  let cof := (p + 1) / 2 ^ n
  let P := E.smul cof P
  let Q := E.smul cof Q
  let Q := E.sub P Q
  let P2 := E.dblIter (n - 1) P
  let Q2 := E.dblIter (n - 1) Q
  if P2 = Q2 ∨ Q2.x ≠ 0 ∨ !(E.dbl P2).isZero ∨ P2.isZero ∨ Q2.isZero then none
  return (P, Q)

end Curve
end MikeVerification.Impl
