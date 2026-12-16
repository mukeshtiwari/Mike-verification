import MikeVerification.Impl.Curve

/-!
# `x`-only Montgomery arithmetic and the `2^e`-isogeny chain of KeyGen

Algorithm 1, line 3 (`TwoIsogenyChain`, "using 4-isogeny steps from [CH17]"), following the
reference implementation `mike_py/dim_one`.

A Montgomery curve `y² = x³ + A x² + x` is represented projectively by `(A24 : C24)` with
`A24 / C24 = (A + 2) / 4`, a point on its Kummer line by `(X : Z)`.

`xdbl` is proved to compute the abscissa of `[2] P` in `MikeVerification.Refine.XOnly`. The
4-isogeny formulas are those of Costello–Hisil; `Refine.XOnly.fourIsogeny_correct` proves that
one step sends its kernel to the point at infinity and every other point to a point of the
codomain curve. `Refine.IsogenyChain.fourIsogenyChain_spec` proves that the traversal of the
strategy below computes the chain in which each kernel is obtained by repeated doubling, and
that every step gets a kernel of exact order 4. That the codomain is the quotient by `⟨[4]K⟩`
is not verified (see `Trusted`).
-/

namespace MikeVerification.Impl
namespace XOnly
variable {p : ℕ}

/-- Kummer-line point `(X : Z)`. -/
abbrev KPt (p : ℕ) := Fp2 p × Fp2 p

/-- Montgomery doubling with projective curve constant `(A24 : C24) = (A + 2 : 4)`. -/
def xdbl (P : KPt p) (A24 C24 : Fp2 p) : KPt p :=
  let t0 := (P.1 + P.2) * (P.1 + P.2)
  let t1 := (P.1 - P.2) * (P.1 - P.2)
  let t2 := t0 - t1
  let t1 := t1 * C24
  (t0 * t1, (t2 * A24 + t1) * t2)

/-- `[2^n] P`. -/
def xdblIter (A24 C24 : Fp2 p) : ℕ → KPt p → KPt p
  | 0, P => P
  | n + 1, P => xdblIter A24 C24 n (xdbl P A24 C24)

/-- Constants of the 4-isogeny with kernel `⟨K⟩`, `K` of order 4 with `[2]K ≠ (0 : 1)`:
returns the codomain `(A24, C24)` and evaluation constants `(c0, c1, c2)`. -/
def fourIsogenyCodomain (K : KPt p) : (Fp2 p × Fp2 p) × (Fp2 p × Fp2 p × Fp2 p) :=
  let c1 := K.1 - K.2
  let c2 := K.1 + K.2
  let t := 2 * (K.2 * K.2)
  let C24 := t * t
  let c0 := 2 * t
  let A24 := (2 * (K.1 * K.1)) * (2 * (K.1 * K.1))
  ((A24, C24), (c0, c1, c2))

/-- Image of a point under the 4-isogeny with constants `(c0, c1, c2)`. -/
def fourIsogenyEval (c : Fp2 p × Fp2 p × Fp2 p) (P : KPt p) : KPt p :=
  let (c0, c1, c2) := c
  let s := P.1 + P.2
  let d := P.1 - P.2
  let X1 := s * c1
  let Z1 := d * c2
  let u := s * d * c0
  let v := (X1 + Z1) * (X1 + Z1)
  let w := (X1 - Z1) * (X1 - Z1)
  ((u + v) * v, w * (w - u))

/-- Inner loop of the balanced strategy: double the top of the stack until it has order `2^2`.
Stack entries are `(point, log₂ order)`, top first. -/
def fill4 (A24 C24 : Fp2 p) : ℕ → List (KPt p × ℕ) → List (KPt p × ℕ)
  | 0, s => s
  | fuel + 1, s =>
    match s with
    | [] => []
    | (P, o) :: rest =>
      if o = 2 then s
      else
        let m := 2 * (o / 4) + o % 2
        fill4 A24 C24 fuel ((xdblIter A24 C24 m P, o - m) :: (P, o) :: rest)

/-- One step of the outer loop: pop the order-4 point, compute the 4-isogeny, push the stack
through it. -/
def chainStep (e : ℕ) (st : (Fp2 p × Fp2 p) × List (KPt p × ℕ)) :
    (Fp2 p × Fp2 p) × List (KPt p × ℕ) :=
  let ((A24, C24), s) := st
  match fill4 A24 C24 (e + 4) s with
  | [] => ((A24, C24), [])
  | (K, _) :: rest =>
    let (cod, c) := fourIsogenyCodomain K
    (cod, rest.map fun (P, o) => (fourIsogenyEval c P, o - 2))

/-- The `2^e`-isogeny `E_A → E_A / ⟨[4] K⟩` as `e / 2` four-isogenies (`e` even), for `K` of
order `2^(e+2)`; returns the image of `K` (a point of order 4 on the codomain). -/
def fourIsogenyChain (A : Fp2 p) (K : KPt p) (e : ℕ) : KPt p :=
  let A24 := (A + 2) / 4
  let st := (List.range (e / 2)).foldl (fun st _ => chainStep e st) ((A24, 1), [(K, e + 2)])
  match st.2 with
  | [(P, _)] => P
  | _ => (0, 0)

end XOnly
end MikeVerification.Impl
