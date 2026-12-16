import Mathlib

/-!
# Primality of the MIKE primes `p = c · 2^f − 1`

`p + 1 = c · 2^f` is fully factored, so primality follows from an `N + 1` test in the
"Gaussian" ring `G N = (ℤ/N)[i] = QuadraticAlgebra (ZMod N) (-1) 0`:

**Theorem** (`prime_of_cert`). Let `N > 1` be odd and `α ∈ G N` with `N(α) = 1`,
`α^(N+1) = 1`, and `α^((N+1)/r) − 1` a unit for every prime `r ∣ N + 1`. Then `N` is prime.

*Proof.* Let `q` be the least prime factor of `N` and `β` the image of `α` in `G q`. Then `β` has
order exactly `N + 1`. If `q ≡ 1 (mod 4)` the Frobenius fixes `β`, so `β^(q-1) = 1` and
`N + 1 ≤ q − 1`, which is impossible since `q ≤ N`. If `q ≡ 3 (mod 4)` the Frobenius is
conjugation, so `β^(q+1) = N(β) = 1`, hence `N + 1 ≤ q + 1` and `q = N`.

The hypotheses are checked by the kernel (`decide +kernel`) with a square-and-multiply on
pairs of naturals (`powN`, proved correct by `toG_powN`). The certificate element is
`α = (t + i)^(N−1)`, which has norm 1 when `N` is prime, for a small `t`. Each certificate is
therefore just `t` and the factorisation of `c` (`Test` does not need to store any large number).
-/

namespace MikeVerification.Math.Primality
open QuadraticAlgebra

/-- `(ℤ/N)[i]`. -/
abbrev G (n : ℕ) := QuadraticAlgebra (ZMod n) (-1) 0

/-! ### The `N + 1` test -/

/-- Reduction `G N → G q` for `q ∣ N`. -/
def red {N q : ℕ} (h : q ∣ N) : G N →+* G q where
  toFun z := ⟨ZMod.castHom h (ZMod q) z.re, ZMod.castHom h (ZMod q) z.im⟩
  map_one' := by ext <;> simp [ZMod.cast_one h]
  map_mul' _ _ := by ext <;> simp [ZMod.cast_add h, ZMod.cast_mul h, ZMod.cast_neg h]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [ZMod.cast_add h]

section Frobenius
variable {q : ℕ} [hq : Fact q.Prime]

instance : CharP (G q) q :=
  charP_of_injective_algebraMap (algebraMap (ZMod q) (G q)).injective q

theorem omega_sq : (ω : G q) ^ 2 = -1 := by
  rw [sq, omega_mul_omega_eq_mk]; ext <;> simp

/-- The Frobenius on `G q`: `z^q = re z + (im z) · ω^q`. -/
theorem pow_q (z : G q) : z ^ q = algebraMap _ _ z.re + z.im • (ω : G q) ^ q := by
  conv_lhs => rw [show z = ⟨z.re, z.im⟩ from rfl, mk_eq_add_smul_omega]
  rw [add_pow_char, ← map_pow, ZMod.pow_card, smul_pow, ZMod.pow_card]

theorem frob_one (h : q % 4 = 1) (z : G q) : z ^ q = z := by
  have hω : (ω : G q) ^ q = ω := by
    obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
    have e : (ω : G q) ^ q = ω ^ (2 * (2 * k) + 1) := by rw [← mul_assoc]; norm_num [← hk]
    rw [e, pow_succ, pow_mul, pow_mul, omega_sq]; simp
  rw [pow_q, hω]; ext <;> simp

theorem frob_three (h : q % 4 = 3) (z : G q) : z ^ q = star z := by
  have hω : (ω : G q) ^ q = -ω := by
    obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 2 + 1 := ⟨q / 4, by omega⟩
    have e : (ω : G q) ^ q = ω ^ (2 * (2 * k + 1) + 1) := by
      congr 1; omega
    rw [e, pow_succ, pow_mul, omega_sq, pow_succ, pow_mul]; simp
  rw [pow_q, hω]; ext <;> simp

end Frobenius

/-- **The `N + 1` primality test** in `(ℤ/N)[i]`. -/
theorem prime_of_cert {N : ℕ} (hN : 1 < N) (hodd : N % 2 = 1) (α : G N)
    (hnorm : norm α = 1) (hpow : α ^ (N + 1) = 1)
    (hdiv : ∀ r, r.Prime → r ∣ N + 1 → IsUnit (α ^ ((N + 1) / r) - 1)) : N.Prime := by
  have hq : N.minFac.Prime := Nat.minFac_prime (by omega)
  set q := N.minFac with hqdef
  have : Fact q.Prime := ⟨hq⟩
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hqle : q ≤ N := Nat.minFac_le (by omega)
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | h2
    · rw [h2] at hqN; omega
    · exact h2
  set β := red hqN α
  have hβpow : β ^ (N + 1) = 1 := by rw [← map_pow, hpow, map_one]
  have hβdiv : ∀ r, r.Prime → r ∣ N + 1 → β ^ ((N + 1) / r) ≠ 1 := by
    intro r hr hrd h
    have u := (hdiv r hr hrd).map (red hqN)
    rw [map_sub, map_pow, map_one, h, sub_self] at u
    exact not_isUnit_zero u
  have hord : orderOf β = N + 1 := orderOf_eq_of_pow_and_pow_div_prime (by omega) hβpow hβdiv
  have hβnorm : norm β = 1 := by
    have := congrArg (ZMod.castHom hqN (ZMod q)) hnorm
    simpa [norm_def, β, red, ZMod.cast_add hqN, ZMod.cast_mul hqN, ZMod.cast_one hqN,
      ZMod.cast_neg hqN, ZMod.cast_sub hqN] using this
  have hunit : IsUnit β := IsUnit.of_pow_eq_one hβpow (by omega)
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h4 | h4
  · -- `β^(q-1) = 1`, so `N + 1 ≤ q - 1`: impossible
    exfalso
    have h1 : β ^ (q - 1) = 1 := by
      have hq1 : β ^ (q - 1) * β = β * 1 := by
        rw [mul_one, ← pow_succ, Nat.sub_add_cancel hq.one_le, frob_one h4]
      rw [mul_comm] at hq1
      exact hunit.mul_left_cancel hq1
    have := Nat.le_of_dvd (by have := hq.two_le; omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1)
    omega
  · -- `β^(q+1) = N(β) = 1`, so `N + 1 ≤ q + 1`
    have h1 : β ^ (q + 1) = 1 := by
      rw [pow_succ, frob_three h4, mul_comm, ← algebraMap_norm_eq_mul_star, hβnorm, map_one]
    have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1)
    exact Nat.prime_def_minFac.mpr ⟨by omega, by omega⟩

/-! ### Kernel-checkable arithmetic -/

/-- Multiplication in `(ℤ/N)[i]` on representatives `< N`. -/
def mulN (N : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + (N - x.2 * y.2 % N)) % N, (x.1 * y.2 + x.2 * y.1) % N)

/-- Square-and-multiply, with `fuel` bounding the number of bits of the exponent. -/
def powN (N : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 0)
  | fuel + 1, x, k =>
    if k = 0 then (1, 0)
    else if k % 2 = 1 then mulN N x (powN N fuel (mulN N x x) (k / 2))
    else powN N fuel (mulN N x x) (k / 2)

/-- Representatives to `G N`. -/
def toG (N : ℕ) (x : ℕ × ℕ) : G N := ⟨x.1, x.2⟩

theorem toG_mulN {N : ℕ} (hN : 0 < N) (x y : ℕ × ℕ) :
    toG N (mulN N x y) = toG N x * toG N y := by
  have hle : x.2 * y.2 % N ≤ N := (Nat.mod_lt _ hN).le
  ext <;> simp [toG, mulN, Nat.cast_sub hle, ZMod.natCast_mod]

theorem toG_one (N : ℕ) : toG N (1, 0) = 1 := by ext <;> simp [toG]

theorem toG_powN {N : ℕ} (hN : 0 < N) :
    ∀ (fuel : ℕ) (x : ℕ × ℕ) (k : ℕ), k < 2 ^ fuel → toG N (powN N fuel x k) = toG N x ^ k
  | 0, x, k, hk => by
    have : k = 0 := by simpa using hk
    subst this; simp [powN, toG_one]
  | fuel + 1, x, k, hk => by
    have hk2 : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
    have ih := toG_powN hN fuel (mulN N x x) (k / 2) hk2
    rw [toG_mulN hN] at ih
    unfold powN
    split_ifs with h0 h1
    · subst h0; simp [toG_one]
    · rw [toG_mulN hN, ih, ← sq, ← pow_mul, ← pow_succ']
      congr 1; omega
    · rw [ih, ← sq, ← pow_mul]
      congr 1; omega

/-- The norm `x₁² + x₂²` of a representative, mod `N`. -/
def normN (N : ℕ) (x : ℕ × ℕ) : ℕ := (x.1 * x.1 + x.2 * x.2) % N

theorem norm_toG {N : ℕ} (x : ℕ × ℕ) : norm (toG N x) = (normN N x : ZMod N) := by
  simp [norm_def, toG, normN, ZMod.natCast_mod]

/-- `z − 1` on representatives. -/
def subOneN (N : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := ((x.1 + (N - 1)) % N, x.2)

theorem toG_subOneN {N : ℕ} (hN : 0 < N) (x : ℕ × ℕ) : toG N (subOneN N x) = toG N x - 1 := by
  have h1 : 1 ≤ N := hN
  ext <;> simp [toG, subOneN, ZMod.natCast_mod, Nat.cast_sub h1]; ring

/-- The Boolean certificate check for `N` with element `α = (t + i)^(N−1)` and candidate prime
divisors `rs` of `N + 1`. -/
def certOK (N t fuel : ℕ) (rs : List ℕ) : Bool :=
  let α := powN N fuel (t, 1) (N - 1)
  1 < N && N % 2 == 1 && N + 1 < 2 ^ fuel && normN N α == 1 &&
    powN N fuel α (N + 1) == (1, 0) &&
    rs.all fun r => Nat.gcd (normN N (subOneN N (powN N fuel α ((N + 1) / r)))) N == 1

/-- A prime dividing a product of primes is one of them. -/
theorem mem_of_dvd_prod {r : ℕ} (hr : r.Prime) :
    ∀ l : List ℕ, (∀ s ∈ l, s.Prime) → r ∣ l.prod → r ∈ l
  | [], _, h => absurd (Nat.le_of_dvd one_pos (by simpa using h)) (by have := hr.two_le; omega)
  | s :: l, hl, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (hl s (by simp))).mp h))
    · exact List.mem_cons_of_mem _ (mem_of_dvd_prod hr l (fun s hs => hl s (by simp [hs])) h)

/-- **Primality of `c · 2^f − 1`** from a certificate: `cs` lists the prime factors of `c`. -/
theorem prime_of_certOK {c f t fuel : ℕ} (cs : List ℕ) (hcs : ∀ s ∈ cs, s.Prime)
    (hc : cs.prod = c) (hpos : 0 < c)
    (h : certOK (c * 2 ^ f - 1) t fuel (2 :: cs) = true) : (c * 2 ^ f - 1).Prime := by
  set N := c * 2 ^ f - 1 with hNdef
  have hN1 : N + 1 = c * 2 ^ f := by
    have : 1 ≤ c * 2 ^ f := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hN, hodd⟩, hfuel⟩, hnorm⟩, hpow⟩, hrs⟩ := h
  have hN0 : 0 < N := by omega
  set α := powN N fuel (t, 1) (N - 1)
  refine prime_of_cert hN hodd (toG N α) ?_ ?_ ?_
  · rw [norm_toG, hnorm, Nat.cast_one]
  · rw [← toG_powN hN0 fuel α (N + 1) hfuel, hpow, toG_one]
  · intro r hr hrd
    have hmem : r ∈ 2 :: cs := by
      rw [hN1] at hrd
      rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
      · exact List.mem_cons_of_mem _ (mem_of_dvd_prod hr cs hcs (hc ▸ h))
      · exact List.mem_cons.mpr
          (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
    have hk : (N + 1) / r < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    have hg := hrs r hmem
    rw [← toG_powN hN0 fuel α _ hk, ← toG_subOneN hN0 (powN N fuel α _),
      isUnit_iff_norm_isUnit, norm_toG, ZMod.isUnit_iff_coprime]
    exact hg

end MikeVerification.Math.Primality
