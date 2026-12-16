import MikeVerification.Impl.Fp2

/-!
# Level-2 theta coordinates in dimensions 2 and 4

Appendix E of the paper (theta structures, Hadamard transform, 2-isogenies in the theta model,
Algorithm 4 `WeilCodomain`) and Algorithm 3 (`AbsoluteMIKEInvariants`), following
`mike_py/dim_two` and `mike_py/dim_four`.

All functions are generic in a commutative ring `F` with an `Inv` (used only for the final
normalisation of the invariants); the protocol instantiates `F = 𝔽_p`, because every theta
coordinate after the Scholten gluing is `𝔽_p`-rational (Theorem F.3).

Dimension-4 theta points are `Vector F 16`, indexed by `Z₂⁴` through the binary expansion
`i = i₀ + 2 i₁ + 4 i₂ + 8 i₃`. The `[i]`-symmetric ones (Eq. (1) of §4.3) are stored
compressed with 10 coordinates.
-/

namespace MikeVerification.Impl
namespace Theta
variable {F : Type*}

/-! ### Dimension 2 -/

/-- A level-2 theta point of an abelian surface `(x : y : z : t)`. -/
structure P2 (F : Type*) where
  x : F
  y : F
  z : F
  t : F
deriving Repr, DecidableEq

namespace P2
variable [CommRing F]

def sq (P : P2 F) : P2 F := ⟨P.x * P.x, P.y * P.y, P.z * P.z, P.t * P.t⟩

/-- The Hadamard transform `H (x)ᵢ = Σⱼ (-1)^⟨i|j⟩ xⱼ` on `Z₂²`. -/
def had (P : P2 F) : P2 F :=
  let t1 := P.x + P.y
  let t2 := P.x - P.y
  let t3 := P.z + P.t
  let t4 := P.z - P.t
  ⟨t1 + t3, t2 + t4, t1 - t3, t2 - t4⟩

/-- The change of theta coordinates induced by `N₁` (Lemma F.5, matrix `M_{N₁}`). -/
def scholtenCob (P : P2 F) : P2 F :=
  let t1 := P.x + P.y
  let t2 := P.x - P.y
  let t3 := P.z + P.t
  let t4 := P.z - P.t
  ⟨t1 + t4, t2 + t3, t1 - t4, t2 - t3⟩

def mul (P Q : P2 F) : P2 F := ⟨P.x * Q.x, P.y * Q.y, P.z * Q.z, P.t * Q.t⟩

end P2

/-- A dimension-2 theta structure, with the precomputation for differential addition. -/
structure Struct2 (F : Type*) where
  null : P2 F
  pre : P2 F

namespace Struct2
variable [CommRing F]

def ofNull (O : P2 F) : Struct2 F :=
  let h := O.sq.had
  let t1 := h.x * h.y
  let t2 := h.z * h.t
  ⟨O, ⟨t2 * h.y, t2 * h.x, t1 * h.t, t1 * h.z⟩⟩

/-- Differential addition: from `P`, `Q` and `P - Q` compute `P + Q`. -/
def diffAdd (S : Struct2 F) (P Q PQ : P2 F) : P2 F :=
  let p := P.sq.had
  let q := Q.sq.had
  let r : P2 F := ⟨S.pre.x * p.x * q.x, S.pre.y * (p.y * q.y), S.pre.z * (p.z * q.z),
    S.pre.t * (p.t * q.t)⟩
  let r := r.had
  let xy := PQ.x * PQ.y
  let zt := PQ.z * PQ.t
  ⟨r.x * zt * PQ.y, r.y * zt * PQ.x, r.z * xy * PQ.t, r.t * xy * PQ.z⟩

end Struct2

/-- The `(2,2)`-isogeny with kernel `⟨[4]T₁, [4]T₂⟩` from 8-torsion points `T₁, T₂` above it
([DMPR24]); `hd.1` moves the input to dual coordinates, `hd.2` the output. Returns the
codomain and the images of `pts`. -/
def twoIsogeny [CommRing F] (T₁ T₂ : P2 F) (pts : List (P2 F)) (hd : Bool × Bool) :
    Struct2 F × List (P2 F) :=
  let T₁ := if hd.1 then T₁.had else T₁
  let T₂ := if hd.1 then T₂.had else T₂
  let a := T₁.sq.had
  let b := T₂.sq.had
  -- names as in `mike_py`: `(xA, xB, _, _) = a`, `(zA, tB, zC, tD) = b`
  let xAtB := a.x * b.y
  let zAxB := b.x * a.y
  let zCtD := b.z * b.t
  let A := b.x * xAtB
  let B := b.y * zAxB
  let C := b.z * xAtB
  let D := b.t * zAxB
  let null : P2 F := ⟨A, B, C, D⟩
  -- the last two "inverses" are deliberately `D, C`
  let inv : P2 F := ⟨a.y * zCtD, a.x * zCtD, D, C⟩
  let null := if hd.2 then null.had else null
  let img := pts.map fun P =>
    let P := if hd.1 then P.had else P
    let P := (P.sq.had).mul inv
    if hd.2 then P.had else P
  (Struct2.ofNull null, img)

/-! ### Dimension 4 -/

/-- A level-2 theta point of an abelian fourfold. -/
abbrev P4 (F : Type*) := Vector F 16

/-- `[i]`-symmetric theta point, stored with its 10 independent coordinates
`x₀ x₁ x₂ x₃ x₅ x₆ x₇ x₉ x₁₁ x₁₅`. -/
abbrev C4 (F : Type*) := Vector F 10

namespace P4
variable [CommRing F]

def sq (P : P4 F) : P4 F := P.map fun a => a * a

def mul (P Q : P4 F) : P4 F := Vector.zipWith (· * ·) P Q

/-- One butterfly stage of the Hadamard transform, along bit `k`. -/
def stage (k : ℕ) (P : P4 F) : P4 F :=
  Vector.ofFn fun j : Fin 16 =>
    let b := 1 <<< k
    let j' : Fin 16 := ⟨(j.val ^^^ b) % 16, Nat.mod_lt _ (by decide)⟩
    if j.val &&& b = 0 then P[j] + P[j'] else P[j'] - P[j]

/-- The Hadamard transform `H (x)ᵢ = Σⱼ (-1)^⟨i|j⟩ xⱼ` on `Z₂⁴` (Appendix E.1). -/
def had (P : P4 F) : P4 F := stage 3 (stage 2 (stage 1 (stage 0 P)))

/-- Indices kept by `compress`. -/
def compIdx : Vector (Fin 16) 10 := #v[0, 1, 2, 3, 5, 6, 7, 9, 11, 15]

def compress (P : P4 F) : C4 F := compIdx.map fun i => P[i]

end P4

namespace C4
variable [CommRing F]

/-- Undo `compress` using the `[i]`-symmetry `x₁ = x₈, x₂ = x₄, x₃ = x₁₂, x₅ = x₁₀,
x₇ = x₁₄, x₁₁ = x₁₃` (§4.3). -/
def decompress (z : C4 F) : P4 F :=
  #v[z[0], z[1], z[2], z[3], z[2], z[4], z[5], z[6], z[1], z[7], z[4], z[8], z[3], z[8], z[6],
    z[9]]

def sq (z : C4 F) : C4 F := z.map fun a => a * a

/-- Projective pseudo-inverse: coordinate `i` becomes `∏_{j ≠ i} zⱼ`. -/
def pseudoInv (z : C4 F) : C4 F :=
  Vector.ofFn fun i : Fin 10 => ((List.finRange 10).filter (· ≠ i)).foldl (fun a j => a * z[j]) 1

/-- The Hadamard transform on compressed points (`mike_py`'s `ThetaPointCompressed.hadamard`);
`MikeVerification.Refine.Theta` proves `decompress (had z) = P4.had (decompress z)`. -/
def had (z : C4 F) : C4 F :=
  let t0 := z[0] + z[9]; let t1 := z[0] - z[9]
  let t2 := z[5] + z[7]; let t3 := z[5] - z[7]
  let t4 := z[2] + z[8]; let t5 := z[2] - z[8]
  let t6 := z[1] + z[6]; let t7 := z[1] - z[6]
  let t8 := z[3] + z[4]; let t9 := z[3] - z[4]
  let s0 := t0 + t2; let s1 := t0 - t2
  let s2 := t1 + t3; let s3 := t1 - t3
  let s4 := t6 + t4; let s5 := t6 - t4
  let r0 := t5 + t5; let r1 := t7 + t7; let r2 := t9 + t9; let r3 := t8 + t8
  let r4 := s4 + s4; let r5 := s5 + s5
  let u0 := s0 + r3; let u1 := s0 - r3
  #v[u0 + r4, s2 + r0, s3 + r1, s1 + r2, s1 - r2, u1 + r5, s2 - r0, u1 - r5, s3 - r1, u0 - r4]

end C4

/-- A dimension-4 theta structure: null point `θ(0)`, its pseudo-inverse, and the
pseudo-inverse of the squared dual null point, as used by doubling. -/
structure Struct4 (F : Type*) where
  null : P4 F
  invNull : P4 F
  invDualSq : P4 F

namespace Struct4
variable [CommRing F]

def ofNull (O : P4 F) : Struct4 F :=
  let c := O.compress
  ⟨O, c.pseudoInv.decompress, c.sq.had.pseudoInv.decompress⟩

/-- From the inverse dual null point `θ̃(0)^{⊙-1}` (output of `WeilCodomain`). -/
def ofInvDual (I : P4 F) : Struct4 F :=
  let c := I.compress.pseudoInv.had
  ⟨c.decompress, c.pseudoInv.decompress, c.sq.had.pseudoInv.decompress⟩

/-- Doubling in level-2 theta coordinates [Dar25b, Alg. 5.2]. -/
def double (S : Struct4 F) (P : P4 F) : P4 F :=
  ((P.sq.had.sq.mul S.invDualSq).had).mul S.invNull

def doubleIter (S : Struct4 F) : ℕ → P4 F → P4 F
  | 0, P => P
  | n + 1, P => S.doubleIter n (S.double P)

end Struct4

/-- Algorithm 4 (`WeilCodomain`): the inverse dual codomain null point `θ̃(0_B)^{⊙-1}` of a
generic 2-isogeny between Weil-type fourfolds, from `P = H(T₃⊙²)`, `Q = H(T₄⊙²)`
(Theorem E.1: two 8-torsion points suffice). -/
def weilCodomain [CommRing F] (P Q : P4 F) : P4 F :=
  let r1 := P[12]
  let r2 := r1 * P[5]
  let r3 := r2 * Q[1]
  let r4 := r3 * P[9]
  let r5 := r4 * P[11]
  let r6 := r5 * Q[15]
  let r7 := r6 * Q[14]
  let r8 := r7 * P[6]
  let b8 := P[0]
  let b7 := b8 * P[2]
  let b6 := b7 * Q[6]
  let b5 := b6 * Q[7]
  let b4 := b5 * P[15]
  let b3 := b4 * P[13]
  let b2 := b3 * Q[9]
  let b1 := b2 * P[1]
  let c0 := r8 * P[4]
  let c12 := (P[8] * P[5]) * b2
  let c5 := r1 * b1
  let c1 := r2 * b2
  let c9 := r3 * b3
  let c11 := r4 * b4
  let c15 := r5 * b5
  let c14 := r6 * b6
  let c6 := r7 * b7
  let c4 := r8 * b8
  #v[c0, c1, c4, c12, c4, c5, c6, c14, c1, c9, c5, c11, c12, c11, c14, c15]

/-- Codomain of the 2-isogeny with kernel `⟨[4]K₁, [4]K₂⟩` (plus `[i]`-images). -/
def isogenyCodomain [CommRing F] (K₁ K₂ : P4 F) : Struct4 F × P4 F :=
  let I := weilCodomain K₁.sq.had K₂.sq.had
  (Struct4.ofInvDual I, I)

/-- Image of a point: `θ_B(f(P)) = H(H(θ_A(P)⊙²) ⊙ θ̃_B(0)^{⊙-1})` (Appendix E.1). -/
def isogenyEval [CommRing F] (I P : P4 F) : P4 F := (P.sq.had.mul I).had

/-- Inner loop of the balanced strategy for the dimension-4 chain. -/
def fill1 [CommRing F] (S : Struct4 F) : ℕ → List ((P4 F × P4 F) × ℕ) → List ((P4 F × P4 F) × ℕ)
  | 0, s => s
  | fuel + 1, s =>
    match s with
    | [] => []
    | ((K₁, K₂), o) :: rest =>
      if o = 1 then s
      else
        let m := o / 2
        fill1 S fuel (((S.doubleIter m K₁, S.doubleIter m K₂), o - m) :: ((K₁, K₂), o) :: rest)

def chainStep [CommRing F] (e : ℕ) (st : Struct4 F × List ((P4 F × P4 F) × ℕ)) :
    Struct4 F × List ((P4 F × P4 F) × ℕ) :=
  let (S, s) := st
  match fill1 S (e + 2) s with
  | [] => (S, [])
  | ((K₁, K₂), _) :: rest =>
    let (S', I) := isogenyCodomain K₁ K₂
    (S', rest.map fun ((A, B), o) => ((isogenyEval I A, isogenyEval I B), o - 1))

/-- The `2^e`-isogeny chain of Algorithm 2, line 12 ([Dar25b, Alg. 6.8] with `WeilCodomain`),
from the 8-torsion-above-kernel points `T₁, T₂`; returns the codomain. -/
def isogenyChain [CommRing F] (S : Struct4 F) (T : P4 F × P4 F) (e : ℕ) : Struct4 F :=
  ((List.range e).foldl (fun st _ => chainStep e st) (S, [(T, e)])).1

/-! ### Invariants (§4.3, Algorithm 3) -/

/-- The nine normalised special moduli computed by `mike_py` from the null point: the squared
`[i]`-even level-(2,2) theta constants (Remark 4.5), divided by the first. -/
def specialModuli [CommRing F] [Inv F] (S : Struct4 F) : Vector F 9 :=
  let x := S.null
  let t0 := x[0] + x[6]; let t1 := x[0] - x[6]
  let t2 := x[9] + x[15]; let t3 := x[9] - x[15]
  let u0 := t0 + t2; let u2 := t0 - t2
  let u1 := t1 + t3; let u3 := t1 - t3
  let s0 := u0 * u0; let s1 := u1 * u1; let s2 := u2 * u2; let s3 := u3 * u3
  let t := 16 * (x[3] * x[5])
  let t0 := s0 + s1; let t1 := s0 - s1
  let t2 := s2 + s3; let t3 := s2 - s3
  let v2 := t0 - t2
  let v1 := t1 + t3; let v3 := t1 - t3
  let s4 := v1 + t; let s5 := v1 - t
  let s6 := v2 + t; let s7 := v2 - t
  let s8 := v3 + t; let s9 := v3 - t
  let d := s0⁻¹
  #v[2 * (s1 * d), 2 * (s2 * d), 2 * (s3 * d), s4 * d, s5 * d, s6 * d, s7 * d, s8 * d, s9 * d]

/-- Power sums `(J₂, J₃, J₄, J₅)` of the normalised moduli (Definition 4.3 / Algorithm 3;
`J₁ = 3` after normalisation and is not output). -/
def absoluteInvariants [CommRing F] [Inv F] (S : Struct4 F) : F × F × F × F :=
  let m := (specialModuli S).toList
  ((m.map (· ^ 2)).sum, (m.map (· ^ 3)).sum, (m.map (· ^ 4)).sum, (m.map (· ^ 5)).sum)

end Theta
end MikeVerification.Impl
