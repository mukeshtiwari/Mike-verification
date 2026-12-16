import MikeVerification.Math.Quaternion
open QuadraticAlgebra Quaternion

/-!
# Secret-key ideals and their rank-2 modules

The quaternion side of MIKE's key generation, proved in full:

* the reduced norm `nrd` and conjugation on `O₀`, matching the quaternion algebra `(-1, -p)_ℚ`;
* Example 2.2: for a left ideal `I = O₀ N + O₀ γ`, the lattice `M_I = ρ₀(I)` is generated over
  `R` by `ρ₀(N), ρ₀(iN), ρ₀(γ), ρ₀(iγ)`, with `ρ₀(iγ) = (-β̄, ᾱ)`;
* Example 2.4: `γ γ̄' = H(ρ₀γ, ρ₀γ') + H(ρ₀γ, ρ₀(iγ')) i` for the Hermitian form
  `H(u, v) = u₁ v̄₁ + u₂ v̄₂` on `R²`;
* Corollary 3.1: the generator `γ = (ω - 1)(1 - x i)`, with
  `(ω - 1)(1 - x i)(1 + x i) = (ω - 1)(1 + x²)` and `nrd γ = n (1 + x²)`;
* Lemma F.2: `(1 + ω i)(ω - 1)(1 - x i) = α + β i` with
  `α = x(p+1)/4 - 1 - (x - 1) ω`, `β = (p+1)/4 + x - (x + 1) ω`;
* Lemma F.1 / Corollary F.1: `nrd α + nrd β = nrd γ ≡ 0 mod 2^{f-1}`, and modulo `2^{f-2}`:
  `nrd α ≡ x`, `nrd β ≡ -x`, `α β̄ = a + b ω` with `a ≡ 1`, `b ≡ -(1 + x²)`.

Throughout `n = (p + 1)/4 = c · 2^{f-2}` (`Params.n`). The paper writes `αβ` for `αβ̄` in
Corollary F.1 (bars are easily lost); its computation is that of `α β̄`, which is what we prove.
-/

namespace Params
namespace O₀
variable {P : Params}

/-! ### Conjugation and reduced norm -/

/-- Quaternion conjugation: `conj (α + β i) = ᾱ - β i` (since `conj(β i) = -i β̄ = -β i`). -/
def conj (x : O₀ P) : O₀ P := ⟨star x.α, -x.β⟩

@[simp] theorem α_conj (x : O₀ P) : (conj x).α = star x.α := rfl
@[simp] theorem β_conj (x : O₀ P) : (conj x).β = -x.β := rfl

/-- The reduced norm `nrd (α + β i) = N(α) + N(β)`. -/
def nrd (x : O₀ P) : ℤ := norm x.α + norm x.β

/-- `x x̄ = nrd x`. -/
theorem mul_conj (x : O₀ P) : x * conj x = ((nrd x : ℤ) : O₀ P) := by
  ext <;> simp [nrd, norm_def] <;> ring

/-- The reduced norm is multiplicative. -/
theorem nrd_mul (x y : O₀ P) : nrd (x * y) = nrd x * nrd y := by
  simp only [nrd, norm_def, α_mul, β_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

theorem conj_mul (x y : O₀ P) : conj (x * y) = conj y * conj x := by
  ext <;> simp <;> ring

@[simp] theorem nrd_one : nrd (1 : O₀ P) = 1 := by simp [nrd]

@[simp] theorem nrd_intCast (k : ℤ) : nrd (k : O₀ P) = k ^ 2 := by
  simp [nrd, norm_def]; ring

theorem nrd_i : nrd (i : O₀ P) = 1 := by simp [nrd, norm_def]

/-- Under `toQuat`, `conj` is the quaternion conjugation of `(-1, -p)_ℚ` … -/
theorem toQuat_conj (x : O₀ P) : toQuat (conj x) = star (toQuat x) := by
  ext <;> simp <;> ring

/-- … and `nrd` is the reduced norm `q q̄` of `(-1, -p)_ℚ`. -/
theorem toQuat_mul_star (x : O₀ P) : toQuat x * star (toQuat x) = ((nrd x : ℚ) : ℍ[ℚ, -1, -(P.p : ℚ)]) := by
  rw [← toQuat_conj, ← map_mul, mul_conj, map_intCast]
  norm_cast

/-! ### Example 2.2: generators of `M_I = ρ₀(I)` -/

/-- Left multiplication splits along `O₀ = R ⊕ R i`: `a y = a.α • y + a.β • (i y)`. -/
theorem mul_eq_smul_add_smul (a y : O₀ P) : a * y = a.α • y + a.β • (i * y) := by
  ext <;> simp <;> ring

/-- `ρ₀(i γ) = (-β̄, ᾱ)` for `γ = α + β i`. -/
theorem ρ₀_i_mul (γ : O₀ P) : ρ₀ (i * γ) = (-star γ.β, star γ.α) := by
  simp [ρ₀_apply]

/-- **Example 2.2.** Every element `a N + b γ` of `I = O₀ N + O₀ γ` maps under `ρ₀` to an
`R`-combination of `ρ₀(N) = (N, 0)`, `ρ₀(iN) = (0, N)`, `ρ₀(γ) = (α, β)`, `ρ₀(iγ) = (-β̄, ᾱ)`;
conversely all such combinations lie in `ρ₀(I)` (take `a = a₁ + a₂ i`, `b = b₁ + b₂ i`). -/
theorem ρ₀_ideal_elem (N : ℤ) (γ a b : O₀ P) :
    ρ₀ (a * (N : O₀ P) + b * γ) = a.α • ρ₀ (N : O₀ P) + a.β • ρ₀ (i * (N : O₀ P)) + b.α • ρ₀ γ +
      b.β • ρ₀ (i * γ) := by
  rw [mul_eq_smul_add_smul a, mul_eq_smul_add_smul b]
  simp only [map_add, map_smul]
  abel

theorem ρ₀_ideal_gen (N : ℤ) (γ : O₀ P) (r₁ r₂ r₃ r₄ : P.R) :
    r₁ • ρ₀ (N : O₀ P) + r₂ • ρ₀ (i * (N : O₀ P)) + r₃ • ρ₀ γ + r₄ • ρ₀ (i * γ) =
      ρ₀ ((ofR r₁ + ofR r₂ * i) * (N : O₀ P) + (ofR r₃ + ofR r₄ * i) * γ) := by
  rw [ρ₀_ideal_elem]
  simp

/-! ### Example 2.4: the Hermitian form on `R²` -/

/-- The standard Hermitian form `H(u, v) = u₁ v̄₁ + u₂ v̄₂` on `R²`. -/
def herm (u v : P.R × P.R) : P.R := u.1 * star v.1 + u.2 * star v.2

/-- **Example 2.4.** `γ γ̄' = H(ρ₀ γ, ρ₀ γ') + H(ρ₀ γ, ρ₀ (i γ')) i`. -/
theorem mul_conj_eq_herm (γ γ' : O₀ P) :
    γ * conj γ' = ofR (herm (ρ₀ γ) (ρ₀ γ')) + ofR (herm (ρ₀ γ) (ρ₀ (i * γ'))) * i := by
  ext <;> simp [herm]

/-- `H(ρ₀ x, ρ₀ x) = nrd x`: `ρ₀` is an isometry onto `(R², H)` (the unimodular lattice
`(R², H_{R²})` of Example 2.4). -/
theorem herm_self (x : O₀ P) : herm (ρ₀ x) (ρ₀ x) = ((nrd x : ℤ) : P.R) := by
  ext <;> simp [herm, nrd, norm_def] <;> ring

/-! ### Corollary 3.1: the secret generator `γ = (ω - 1)(1 - x i)` -/

/-- The generator of Corollary 3.1, `γ_x = (ω - 1)(1 - x i)`. -/
def gamma (x : ℤ) : O₀ P := (ofR ω - 1) * (1 - (x : O₀ P) * i)

theorem one_sub_mul_one_add (x : ℤ) :
    (1 - (x : O₀ P) * i) * (1 + (x : O₀ P) * i) = (Int.cast (1 + x ^ 2) : O₀ P) := by
  ext <;> simp [-Int.cast_add, -Int.cast_pow]; ring

/-- The computation in the proof of Corollary 3.1: `γ (1 + x i) = (ω - 1)(1 + x²)`. -/
theorem gamma_mul (x : ℤ) :
    gamma x * (1 + (x : O₀ P) * i) = (ofR ω - 1) * (Int.cast (1 + x ^ 2) : O₀ P) := by
  rw [gamma, mul_assoc, one_sub_mul_one_add]

theorem nrd_omega_sub_one : nrd (ofR ω - 1 : O₀ P) = P.n := by
  simp [nrd, norm_def]

theorem nrd_one_sub_mul_i (x : ℤ) : nrd (1 - (x : O₀ P) * i) = 1 + x ^ 2 := by
  simp [nrd, norm_def]; ring

/-- `nrd γ_x = n (1 + x²)`. -/
theorem nrd_gamma (x : ℤ) : nrd (gamma x : O₀ P) = P.n * (1 + x ^ 2) := by
  rw [gamma, nrd_mul, nrd_omega_sub_one, nrd_one_sub_mul_i]

/-! ### Lemma F.2 -/

/-- The generator of Lemma F.2, `γ'_x = (1 + ω i)(ω - 1)(1 - x i) = (1 + ω i) γ_x`. -/
def gamma' (x : ℤ) : O₀ P := (1 + ofR ω * i) * gamma x

/-- `α = x (p+1)/4 - 1 - (x - 1) ω`. -/
def alphaF (x : ℤ) : P.R := ⟨x * P.n - 1, -(x - 1)⟩

/-- `β = (p+1)/4 + x - (x + 1) ω`. -/
def betaF (x : ℤ) : P.R := ⟨P.n + x, -(x + 1)⟩

/-- **Lemma F.2 (2).** `γ'_x = α + β i`. -/
theorem gamma'_eq (x : ℤ) : (gamma' x : O₀ P) = ⟨alphaF x, betaF x⟩ := by
  ext <;> simp [gamma', gamma, alphaF, betaF] <;> ring

theorem nrd_one_add_omega_i : nrd (1 + ofR ω * i : O₀ P) = 1 + P.n := by
  simp [nrd, norm_def]

/-- `nrd γ'_x = (1 + n) n (1 + x²)`. -/
theorem nrd_gamma' (x : ℤ) : nrd (gamma' x : O₀ P) = (1 + P.n) * (P.n * (1 + x ^ 2)) := by
  rw [gamma', nrd_mul, nrd_one_add_omega_i, nrd_gamma]

/-- `2^{f-2} ∣ n`. -/
theorem two_pow_dvd_n : (2 : ℤ) ^ (P.f - 2) ∣ (P.n : ℤ) :=
  ⟨P.c, by simp [n, mul_comm]⟩

/-- For odd `x`, `2^{f-1} ∣ nrd γ'_x`; in particular `nrd γ ≡ 0 mod 2^{e+1}` as used in the proof
of Lemma F.1 (since `e + 1 ≤ f - 1`). -/
theorem two_pow_dvd_nrd_gamma' {x : ℤ} (hx : Odd x) :
    (2 : ℤ) ^ (P.f - 1) ∣ nrd (gamma' x : O₀ P) := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨m, hm⟩ := (two_pow_dvd_n (P := P))
  have hf : P.f - 1 = (P.f - 2) + 1 := by have := P.hf; omega
  rw [nrd_gamma', hm, hf, pow_succ]
  exact ⟨(1 + 2 ^ (P.f - 2) * m) * m * (2 * k ^ 2 + 2 * k + 1), by ring⟩

theorem two_pow_e_dvd_nrd_gamma' {x : ℤ} (hx : Odd x) :
    (2 : ℤ) ^ (P.e + 1) ∣ nrd (gamma' x : O₀ P) :=
  (pow_dvd_pow 2 (by have := P.he; omega)).trans (two_pow_dvd_nrd_gamma' hx)

/-- In Lemma F.1, `nrd(α) + nrd(β) = nrd(γ)`. -/
theorem norm_alphaF_add_norm_betaF (x : ℤ) :
    norm (alphaF x : P.R) + norm (betaF x : P.R) = nrd (gamma' x : O₀ P) := by
  rw [gamma'_eq]; rfl

/-! ### Corollary F.1 -/

theorem norm_alphaF (x : ℤ) :
    norm (alphaF x : P.R) = x + P.n * (x ^ 2 * P.n - 3 * x + 1) := by
  simp [alphaF, norm_def]; ring

theorem norm_betaF (x : ℤ) :
    norm (betaF x : P.R) = -x + P.n * (P.n + 3 * x + x ^ 2) := by
  simp [betaF, norm_def]; ring

/-- `α β̄ = a + b ω` with `a = 1 + n(xn - x - 2 + x²)`, `b = -(1 + x²) + n(1 + x²)`
(Equations (19), (20)). -/
theorem alphaF_mul_star_betaF (x : ℤ) :
    (alphaF x : P.R) * star (betaF x) =
      ⟨1 + P.n * (x * P.n - x - 2 + x ^ 2), -(1 + x ^ 2) + P.n * (1 + x ^ 2)⟩ := by
  ext <;> simp [alphaF, betaF] <;> ring

private theorem modEq_add_of_dvd {m k b K : ℤ} (h : m ∣ k) : b + k * K ≡ b [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (by
    rw [show b - (b + k * K) = -(k * K) by ring]
    exact dvd_neg.mpr (h.mul_right K))

/-- **Corollary F.1.** Modulo `2^{f-2}`: `nrd α ≡ x`, `nrd β ≡ -x`, and `α β̄ = a + b ω` with
`a ≡ 1`, `b ≡ -(1 + x²)`. (No parity assumption on `x` is needed.) -/
theorem corollaryF1 (x : ℤ) :
    norm (alphaF x : P.R) ≡ x [ZMOD 2 ^ (P.f - 2)] ∧
    norm (betaF x : P.R) ≡ -x [ZMOD 2 ^ (P.f - 2)] ∧
    ((alphaF x : P.R) * star (betaF x)).re ≡ 1 [ZMOD 2 ^ (P.f - 2)] ∧
    ((alphaF x : P.R) * star (betaF x)).im ≡ -(1 + x ^ 2) [ZMOD 2 ^ (P.f - 2)] := by
  have h := two_pow_dvd_n (P := P)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_alphaF]; exact modEq_add_of_dvd h
  · rw [norm_betaF]; exact modEq_add_of_dvd h
  · rw [alphaF_mul_star_betaF]; exact modEq_add_of_dvd h
  · rw [alphaF_mul_star_betaF]; exact modEq_add_of_dvd h

/-- Consequently `nrd α` and `nrd β` are odd for odd `x` (a hypothesis of Lemma F.1). -/
theorem odd_norm_alphaF_betaF {x : ℤ} (hx : Odd x) :
    Odd (norm (alphaF (P := P) x)) ∧ Odd (norm (betaF (P := P) x)) := by
  have h2 : (2 : ℤ) ∣ P.n := by
    obtain ⟨m, hm⟩ := two_pow_dvd_n (P := P)
    refine ⟨2 ^ (P.f - 3) * m, ?_⟩
    rw [hm, ← mul_assoc, ← pow_succ']
    congr 2; have := P.hf; omega
  obtain ⟨d, hd⟩ := h2
  rw [norm_alphaF, norm_betaF, hd]
  obtain ⟨k, rfl⟩ := hx
  exact ⟨⟨k + d * ((2 * k + 1) ^ 2 * (2 * d) - 3 * (2 * k + 1) + 1), by ring⟩,
    ⟨-k - 1 + d * (2 * d + 3 * (2 * k + 1) + (2 * k + 1) ^ 2), by ring⟩⟩

end O₀
end Params
