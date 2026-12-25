/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# The Mąkowski–Schinzel conjecture

Mąkowski and Schinzel conjectured that
$$\sigma(\varphi(n)) \ge \frac{n}{2}$$
for every positive integer $n$, where $\varphi$ is Euler's totient function and $\sigma$ is the
sum-of-divisors function. Equality holds at $n = 2$.

Ford proved the weaker bound $\sigma(\varphi(n)) > n / 39.4$. Pomerance verified the conjecture
for all $n \le 10^{60}$ and for all $n$ whose largest prime factor is at most $10^6$. The general
conjecture remains open.

*References:*
- [MaSc64] A. Mąkowski and A. Schinzel, *On the functions $\varphi(n)$ and $\sigma(n)$*,
  Colloq. Math. **13** (1964), 95–99.
- [Fo02] K. Ford, *An explicit sieve bound and small values of $\sigma(\varphi(m))$*,
  Period. Math. Hungar. **43** (2002), 15–29.
- [Po26] C. Pomerance, *A bound for the Mąkowski–Schinzel conjecture concerning the arithmetic
  functions $\sigma$ and $\varphi$*, preprint, November 2026.
-/

@[expose] public section

namespace MakowskiSchinzelConjecture

/-- Every positive integer is at most the sum of its positive divisors. -/
@[category API, AMS 11]
lemma le_sigma_one {m : ℕ} (hm : 1 ≤ m) : m ≤ ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m (by omega))

/-- Multiplying the argument by `p` multiplies the sum of divisors by at least `p`. -/
@[category API, AMS 11]
lemma mul_sigma_one_le_sigma_one_mul {p m : ℕ} (hp : 0 < p) (hm : m ≠ 0) :
    p * ArithmeticFunction.sigma 1 m ≤ ArithmeticFunction.sigma 1 (p * m) := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  have himage : m.divisors.image (p * ·) ⊆ (p * m).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨mul_dvd_mul_left p hd.1, mul_ne_zero hp.ne' hm⟩
  calc
    ∑ d ∈ m.divisors, p * d = ∑ d ∈ m.divisors.image (p * ·), d := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp h
    _ ≤ ∑ d ∈ (p * m).divisors, d := Finset.sum_le_sum_of_subset himage

/-- The bound is sharp at `n = 2`: `2 * σ(φ(2)) = 2`. -/
@[category test, AMS 11]
theorem makowski_schinzel_sharp_at_two :
    2 * ArithmeticFunction.sigma 1 (Nat.totient 2) = 2 := by
  simp [Nat.totient_two, ArithmeticFunction.sigma_one]

/-- The conjecture holds at `n = 1`. -/
@[category test, AMS 11]
theorem makowski_schinzel_one :
    1 ≤ 2 * ArithmeticFunction.sigma 1 (Nat.totient 1) := by
  simp [Nat.totient_one, ArithmeticFunction.sigma_one]

/-- The conjecture holds at every prime. -/
@[category test, AMS 11]
theorem makowski_schinzel_prime {p : ℕ} (hp : p.Prime) :
    p ≤ 2 * ArithmeticFunction.sigma 1 (Nat.totient p) := by
  rw [Nat.totient_prime hp]
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 1 ≤ p - 1 := by omega
  calc
    p ≤ 2 * (p - 1) := by omega
    _ ≤ 2 * ArithmeticFunction.sigma 1 (p - 1) :=
      Nat.mul_le_mul_left 2 (le_sigma_one hpos)

/-- The conjecture holds at every prime power `p ^ k` with `k ≥ 1`. -/
@[category test, AMS 11]
theorem makowski_schinzel_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k ≤ 2 * ArithmeticFunction.sigma 1 (Nat.totient (p ^ k)) := by
  rw [Nat.totient_prime_pow hp (by omega)]
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 1 ≤ p ^ (k - 1) * (p - 1) := by
    have : 1 ≤ p - 1 := by omega
    exact Nat.mul_pos (pow_pos hp.pos _) this
  calc
    p ^ k = p * p ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ (2 * (p - 1)) * p ^ (k - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (p ^ (k - 1) * (p - 1)) := by ring
    _ ≤ 2 * ArithmeticFunction.sigma 1 (p ^ (k - 1) * (p - 1)) :=
      Nat.mul_le_mul_left 2 (le_sigma_one hpos)

/-- If the inequality holds at `n` and a prime `p` divides `n`, then it holds at `p * n`. -/
@[category test, AMS 11]
theorem makowski_schinzel_mul_of_prime_dvd {p n : ℕ} (hp : p.Prime) (hnpos : 1 ≤ n) (hdvd : p ∣ n)
    (hn : n ≤ 2 * ArithmeticFunction.sigma 1 (Nat.totient n)) :
    p * n ≤ 2 * ArithmeticFunction.sigma 1 (Nat.totient (p * n)) := by
  have hφ : Nat.totient n ≠ 0 := (Nat.totient_pos.mpr hnpos).ne'
  rw [Nat.totient_mul_of_dvd hdvd]
  calc
    p * n ≤ p * (2 * ArithmeticFunction.sigma 1 (Nat.totient n)) :=
      Nat.mul_le_mul_left p hn
    _ = 2 * (p * ArithmeticFunction.sigma 1 (Nat.totient n)) := by ring
    _ ≤ 2 * ArithmeticFunction.sigma 1 (p * Nat.totient n) :=
      Nat.mul_le_mul_left 2 (mul_sigma_one_le_sigma_one_mul hp.pos hφ)

/--
Mąkowski–Schinzel conjecture. For every positive integer `n`,
`σ(φ(n)) ≥ n / 2`.
-/
@[category research open, AMS 11]
theorem makowski_schinzel_conjecture :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 * ArithmeticFunction.sigma 1 (Nat.totient n) := by
  sorry

end MakowskiSchinzelConjecture
