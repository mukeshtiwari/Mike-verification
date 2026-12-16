import MikeVerification.Impl.Curve
import MikeVerification.Impl.Theta

/-!
# The gluing `F_glue = F₃ ∘ F₂ ∘ F₁` (Appendix F)

Theorem F.2 splits the first three 2-isogenies of Alice's 4-dimensional isogeny into
* `F₁ = Diag(Γ, Γ)`, the Scholten gluing `Γ : E × E^σ → W'(E)` (F.3: Lemma F.4, Theorem F.3,
  Algorithms 5–6);
* `F₂ = Diag(φ_U, φ_V) : W'(E)² → S_U × S_V`, two (2,2)-isogenies (F.4, Lemma F.5);
* `F₃ : S_U × S_V → X`, the gluing into a fourfold of Weil type (F.5, Lemma F.6, Algorithm 7).

Algorithms 9–10 (`ComputeGluing`, `EvalGluing`) are `gluingIsogeny` below. We follow the
reference implementation `mike_py/gluing` operation for operation. From `Γ` onwards all theta
coordinates are `𝔽_p`-rational (Theorem F.3), so they live in `ZMod p`.
-/

namespace MikeVerification.Impl
namespace Gluing
open Theta
variable {p : ℕ}

/-! ### Scholten gluing `Γ` (Appendix F.3) -/

/-- Barycentric coordinates `(u : v : w)` of `P ± Q`: `x(P+Q) = (u-v)/w`, `x(P-Q) = (u+v)/w`
([Dup25, Alg. 2]). -/
def addComponents (E : Curve (Fp2 p)) (P Q : Pt (Fp2 p)) : Fp2 p × Fp2 p × Fp2 p :=
  let dx := P.x - Q.x
  let w := dx * dx
  let v := 2 * (P.y * Q.y)
  let u := P.y * P.y + Q.y * Q.y - (E.a₂ + P.x + Q.x) * w
  (u, v, w)

/-- The coefficients `m₀, m₁, m₂, m₃ ∈ 𝔽_p` of Lemma F.4 from `[2]P₈ = (α : β)`:
`m₀ = αᾱ + ββ̄`, `m₂ = ββ̄ - αᾱ`, `2αβ̄ = m₁ + i m₃` (here `β = 1`). -/
def symmetricCob (E : Curve (Fp2 p)) (P8 : Pt (Fp2 p)) : ZMod p × ZMod p × ZMod p × ZMod p :=
  let α := (E.dbl P8).x
  let nα := α.nrm
  let t0 := 2 * α
  (nα + 1, t0.re, 1 - nα, t0.im)

/-- `θ^{W(E)}(X, ±X^σ)⊙²` from Lemma F.4's change of coordinates (`mike_py`'s
`point_to_squared_theta_point`). -/
def pointToSqTheta (m : ZMod p × ZMod p × ZMod p × ZMod p) (P : Pt (Fp2 p)) : P2 (ZMod p) :=
  let (m0, m1, m2, m3) := m
  let x := P.x
  let nx := x.nrm
  let t0 := nx + 1
  let t1 := nx - 1
  let tmp := 2 * x
  let t2 := tmp.re
  let t3 := tmp.im
  let X := m0 * t0 - m1 * t2
  let Y := m0 * t2 - m1 * t0
  let Z := m2 * t1 - m3 * t3
  let T := m2 * t3 + m3 * t1
  ⟨X * X, Y * Y, Z * Z, -(T * T)⟩

/-- The point `J = (y : y : x : x)` used to compute images through `Γ`. -/
def jPre (m : ZMod p × ZMod p × ZMod p × ZMod p) (P8 Q8 : Pt (Fp2 p)) : P2 (ZMod p) :=
  let T1 := (pointToSqTheta m P8).had
  let T2 := (pointToSqTheta m Q8).had
  let x := T1.x * T2.z
  let y := T1.z * T2.x
  ⟨y, y, x, x⟩

/-- Algorithm 5 (`ScholtenGluingPrecom`): `(A, B, C, 4D, 4E)`. -/
def superglue (m : ZMod p × ZMod p × ZMod p × ZMod p) :
    ZMod p × ZMod p × ZMod p × ZMod p × ZMod p :=
  let (m0, m1, m2, m3) := m
  let a0 := m0 * m0
  let a1 := m1 * m1
  let a2 := m2 * m2
  (a1 + a2, a0 - a1, a0 - a2, 4 * (m0 * m1), 4 * (m2 * m3))

/-- Algorithm 6 (`ScholtenGluingCompute`) followed by the image computation: the theta point of
`Γ(P, σ(P))` (Theorem F.3 / Corollary F.2), optionally in the coordinates of Lemma F.5. -/
def scholtenImage (E : Curve (Fp2 p)) (P shift : Pt (Fp2 p))
    (pre : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) (J : P2 (ZMod p)) (cob : Bool) :
    P2 (ZMod p) :=
  let (u, v, w) := addComponents E P shift
  let uA := u.nrm
  let vA := v.nrm
  let wA := w.nrm
  let t0 := u * u - v * v
  let tp := t0 + w * w
  let tm := t0 - w * w
  let tpA := tp.nrm
  let tmA := tm.nrm
  let UV := tp * Fp2.conj (u * w)
  let (a, b, c, d, e) := pre
  let t0 := 4 * (uA * wA)
  let t1 := d * UV.re
  let t2 := e * UV.im
  let α := a * tpA + c * t0 - t1 - t2
  let γ := c * tpA + a * t0 - t1 + t2
  let β := b * tmA
  let δ := -b * 4 * (vA * wA)
  let img := ((⟨α, β, γ, δ⟩ : P2 (ZMod p)).mul J).had
  if cob then img.scholtenCob else img

/-- Corollary F.2: the `U`-images are obtained from the `V`-images. -/
def uFromV (V : P2 (ZMod p)) : P2 (ZMod p) :=
  let t0 := V.x + V.t
  let t1 := V.x - V.t
  let t2 := V.y + V.z
  let t3 := V.y - V.z
  ⟨t1 + t2, t0 + t3, t0 - t3, t2 - t1⟩

/-- Pairs of dimension-2 theta points (one on each factor of `W'(E)²` or `S_U × S_V`). -/
abbrev Pair (p : ℕ) := P2 (ZMod p) × P2 (ZMod p)

/-- Result of `F₁`: the kernel of `F₂` (`U₁, U₂, V₁, V₂`), the images of the gluing basis, and
the images of `T ± T₃` for the two chain-kernel points `T`. -/
structure ScholtenOut (p : ℕ) where
  diag : P2 (ZMod p) × P2 (ZMod p) × P2 (ZMod p) × P2 (ZMod p)
  glue : List (Pair p)
  plus : List (Pair p)
  minus : List (Pair p)

/-- `F₁ = Diag(Γ, Γ)` applied to everything we need (Alg. 9 lines 2–4, 9; Alg. 10 lines 1–6). -/
def scholtenIsogeny (E : Curve (Fp2 p)) (sch : Pt (Fp2 p) × Pt (Fp2 p)) (diag : Pt (Fp2 p) × Pt (Fp2 p))
    (glue : List (Pt (Fp2 p) × Pt (Fp2 p))) (chain : List (Pt (Fp2 p) × Pt (Fp2 p))) : ScholtenOut p :=
  let (P8, Q8) := sch
  let m := symmetricCob E P8
  let J := jPre m P8 Q8
  let pre := superglue m
  let image (P : Pt (Fp2 p)) (cob : Bool) := scholtenImage E P P8 pre J cob
  let V1 := image diag.1 false
  let V2 := image diag.2 false
  let U1 := uFromV V2
  let U2 := uFromV V1
  let T := glue.headD (.zero, .zero)
  { diag := (U1.scholtenCob, U2.scholtenCob, V1.scholtenCob, V2.scholtenCob)
    glue := glue.map fun (a, b) => (image a true, image b true)
    plus := chain.map fun (a, b) => (image (E.add a T.1) true, image (E.add b T.2) true)
    minus := chain.map fun (a, b) => (image (E.sub a T.1) true, image (E.sub b T.2) true) }

/-! ### Diagonal isogeny `F₂ = Diag(φ_U, φ_V)` (Appendix F.4) -/

/-- `F₂`, plus one differential addition giving the image of `T₃ + 2T₄`. -/
def diagonalIsogeny (o : ScholtenOut p) : List (Pair p) × List (Pair p) × List (Pair p) :=
  let n := o.plus.length
  let all := o.glue ++ o.plus ++ o.minus
  let (U1, U2, V1, V2) := o.diag
  let (cu, us) := twoIsogeny U1 U2 (all.map (·.1)) (true, false)
  let (cv, vs) := twoIsogeny V1 V2 (all.map (·.2)) (false, true)
  let g (k : ℕ) : Pair p := (us.getD k default, vs.getD k default)
  let u21 := cu.diffAdd (us.getD 2 default) (us.getD 1 default) (us.getD 0 default)
  let v21 := cv.diffAdd (vs.getD 2 default) (vs.getD 1 default) (vs.getD 0 default)
  ([g 0, g 1, g 2, (u21, v21)],
   (List.range n).map fun k => g (3 + k),
   (List.range n).map fun k => g (3 + n + k))
where
  default : P2 (ZMod p) := ⟨0, 0, 0, 0⟩

/-! ### Gluing into a fourfold of Weil type `F₃` (Appendix F.5) -/

/-- `∏_{j ≠ i} xⱼ` for each `i`. -/
def pseudoInvList [CommRing F] : List F → List F
  | l => (List.range l.length).map fun i => (l.eraseIdx i).prod

/-- The product theta structure on `S_U × S_V` (Kronecker product, [DD26, §2.6]) followed by
the change of coordinates `M_{N₂}` of Lemma F.6 ("4 independent twisted Hadamard transforms").
-/
def dimTwoToFour (P Q : P2 (ZMod p)) : P4 (ZMod p) :=
  let a : Fin 4 → ZMod p := ![P.x, P.y, P.z, P.t]
  let b : Fin 4 → ZMod p := ![Q.x, Q.y, Q.z, Q.t]
  let c (k : ℕ) : ZMod p := a ⟨k % 4, Nat.mod_lt _ (by decide)⟩ * b ⟨k / 4 % 4, Nat.mod_lt _ (by decide)⟩
  let h (w x y z : ZMod p) : P2 (ZMod p) := (⟨w, x, y, z⟩ : P2 (ZMod p)).had
  let o0 := h (c 0) (c 5) (c 10) (c 15)
  let o1 := h (c 4) (c 1) (c 14) (c 11)
  let o2 := h (c 2) (c 7) (c 8) (c 13)
  let o3 := h (c 6) (c 3) (c 12) (c 9)
  #v[o0.x, o0.y, o0.z, o0.t, o1.x, o1.y, o1.z, o1.t, o2.x, o2.y, o2.z, o2.t, o3.x, o3.y, o3.z,
    o3.t]

/-- Algorithm 7 (`GluingCodomain`): solve the HIIP on the graph of Figure 14; returns
`θ̃^X(0)^{⊙-1}` and `θ̃^X([2^{f-5}]F_glue(T₃))^{⊙-1}`. Input: `H(Tₖ⊙²)` for
`T₃, T₄, T₃₊₄, T₃₊₄₊₄`. -/
def solveHIIP (k : List (P4 (ZMod p))) : P4 (ZMod p) × P4 (ZMod p) :=
  let z : P4 (ZMod p) := Vector.replicate 16 0
  let k0 := k.getD 0 z
  let k1 := k.getD 1 z
  let k2 := k.getD 2 z
  let k3 := k.getD 3 z
  let l4 := (k0[4] * k0[6], k0[0] * k0[6], k0[0] * k0[2])
  let l8 := (k1[8] * k1[9], k1[0] * k1[9], k1[0] * k1[1])
  let l12 := (k2[12] * k2[15], k2[0] * k2[15], k2[0] * k2[3])
  let t812 := l8.1 * l12.1
  let t412 := l4.1 * l12.1
  let t48 := l4.1 * l8.1
  let comp : C4 (ZMod p) := #v[t812 * l4.1, t412 * l8.2.1, t812 * l4.2.1, t48 * l12.2.1, 0,
    t812 * l4.2.2, 0, t412 * l8.2.2, 0, t48 * l12.2.2]
  let inv := comp.decompress
  let idx : List (Fin 16) := [0, 1, 2, 3, 8, 9, 10, 15]
  let t3 := idx.map fun i => k0[i] * inv[i]
  let t30 := t3.getD 0 0
  let den := k3[8] * inv[8]
  let t3 := (List.range 8).map fun j =>
    if j = 6 then t30 * k3[2] * inv[2] else t3.getD j 0 * den
  let t3 := pseudoInvList t3
  let g (j : ℕ) := t3.getD j 0
  (inv, #v[g 0, g 1, g 2, g 3, g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 4, g 5, g 6, g 7])

/-- Indices of the non-vanishing coordinates of `θ̃^X(0)`. -/
def nonZero : List (Fin 16) := [0, 1, 2, 3, 4, 6, 8, 9, 12, 15]

/-- `F₃ : S_U × S_V → X`: codomain theta structure and the images (through all of `F_glue`) of
the two chain-kernel points, `θ^X(F(T)) = H(θ̃^X(T₃')^{⊙-1} ⊙ H(θ(T+T₃) ⊙ θ(T-T₃)))`
(Alg. 10, line 10). -/
def dimFourGluing (glue plus minus : List (Pair p)) : Struct4 (ZMod p) × List (P4 (ZMod p)) :=
  let k := glue.map fun (u, v) => (dimTwoToFour u v).sq.had
  let (invDual, invT3) := solveHIIP k
  let nz := pseudoInvList (nonZero.map fun i => invDual[i])
  let dual : P4 (ZMod p) := Vector.ofFn fun i =>
    match nonZero.idxOf? i with
    | some j => nz.getD j 0
    | none => 0
  let S := Struct4.ofNull dual.had
  let img := (plus.zip minus).map fun ((pu, pv), (mu, mv)) =>
    let t := ((dimTwoToFour pu pv).mul (dimTwoToFour mu mv)).had
    (t.mul invT3).had
  (S, img)

/-- The whole gluing `F_glue` (Algorithms 9 and 10). -/
def gluingIsogeny (E : Curve (Fp2 p)) (sch diag : Pt (Fp2 p) × Pt (Fp2 p)) (glue chain : List (Pt (Fp2 p) × Pt (Fp2 p))) :
    Struct4 (ZMod p) × List (P4 (ZMod p)) :=
  let o := scholtenIsogeny E sch diag glue chain
  let (g, pl, mi) := diagonalIsogeny o
  dimFourGluing g pl mi

end Gluing
end MikeVerification.Impl
