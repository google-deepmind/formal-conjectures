/-
Copyright 2025 The Formal Conjectures Authors.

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
# Lemoine's conjectures and variants

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Lemoine%27s_conjecture)
- [Ki85] J. O. Kiltinen and P. B. Young, *Goldbach, Lemoine, and a Know/Don't Know Problem*,
  Math. Mag. **58** (1985), 195–203.
- [Ho93] L. Hodges, *A lesser-known Goldbach conjecture*, Math. Mag. **66** (1993), 45–47.
- [Ch73] J. R. Chen, *On the representation of a larger even integer as the sum of a prime and the
  product of at most two primes*, Sci. Sinica **16** (1973), 157–176.
- [HR74] H. Halberstam and H.-E. Richert, *Sieve Methods*, Academic Press, 1974, Ch. 11.
- [Su08] Z.-W. Sun, *On sums of primes and triangular numbers*, J. Comb. Number Theory **1**
  (2009), 65–76 (arXiv:0803.3737).
-/

@[expose] public section

namespace Lemoine

def OddPrime (n : ℕ) : Prop :=
  n ≠ 2 ∧ n.Prime

/-- `IsLemoineSum n` holds when `n = p + 2q` for some prime numbers `p` and `q`. -/
def IsLemoineSum (n : ℕ) : Prop :=
  ∃ (p q : ℕ), p.Prime ∧ q.Prime ∧ p + 2 * q = n

/-- `IsSemiprime m` holds when `m` is the product of two prime numbers (counted with
multiplicity). -/
def IsSemiprime (m : ℕ) : Prop :=
  ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ m = q₁ * q₂

/-- `IsAlmostPrime2 m` ($P_2$) holds when `m` is either prime or a semiprime. -/
def IsAlmostPrime2 (m : ℕ) : Prop :=
  m.Prime ∨ IsSemiprime m

/--
For all odd integers $n ≥ 7$ there are prime numbers $p,q$ such that $n = p+2q$.
-/
@[category research open, AMS 11]
theorem lemoine_conjecture (n : ℕ) (hn : 6 < n) (odd : Odd n) :
    ∃ (p q : ℕ), p.Prime ∧ q.Prime ∧ p + 2 * q = n := by
  sorry

/--
For all odd integers $n ≥ 9$ there are odd prime numbers $p,q,r,s$ and natural numbers $a,b$
such that $p+2q = n$, $2+pq = 2^a+r$, $2p+q = 2^b+s$
-/
@[category research open, AMS 11]
theorem lemoine_conjecture_extension (n : ℕ) (hn : 8 < n) (odd : Odd n) :
    ∃ (p q r s a b : ℕ), OddPrime p ∧ OddPrime q ∧ OddPrime r ∧ OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s := by
  sorry

/-- Threshold sharpness: the odd integer $5$ does not admit a representation $p + 2q$ with
$p, q$ prime. -/
@[category test, AMS 11]
theorem not_isLemoineSum_five : ¬ IsLemoineSum 5 := by
  rintro ⟨p, q, hp, hq, heq⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- Smallest odd Lemoine representation: $7 = 3 + 2 \cdot 2$. -/
@[category test, AMS 11]
theorem isLemoineSum_seven : IsLemoineSum 7 :=
  ⟨3, 2, by decide, by decide, by decide⟩

/-- In any Lemoine representation $p + 2q = n$ of an odd integer $n$, the prime summand $p$ is
necessarily an `OddPrime`. -/
@[category API, AMS 11]
theorem oddPrime_left_of_odd_add_two_mul {n p q : ℕ} (hodd : Odd n) (hp : p.Prime)
    (heq : p + 2 * q = n) : OddPrime p := by
  refine ⟨?_, hp⟩
  rintro rfl
  rcases hodd with ⟨k, hk⟩
  omega

/-- Every Lemoine representation $n = p + 2q$ immediately yields a ternary Goldbach representation
$n = p + q + q$. -/
@[category API, AMS 11]
theorem exists_sum_three_primes_of_isLemoineSum {n : ℕ} (h : IsLemoineSum n) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  rcases h with ⟨p, q, hp, hq, heq⟩
  exact ⟨p, q, q, hp, hq, hq, by omega⟩

/-- Complementary small-prime divisor duality for Lemoine shifts: if `n` has no Lemoine
representation, then for every prime `q` with `2 * q + 2 ≤ n`, the shifted integer `n - 2 * q` has
a prime divisor `r` satisfying `r ∣ (n - 2 * q)` and `r ^ 2 ≤ n - 2 * q`. -/
@[category API, AMS 11]
theorem not_isLemoineSum_exists_small_prime_dvd {n : ℕ} (h : ¬ IsLemoineSum n)
    {q : ℕ} (hq : q.Prime) (hq_lt : 2 * q + 2 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (n - 2 * q) ∧ r ^ 2 ≤ n - 2 * q := by
  have hm : ¬ (n - 2 * q).Prime := fun hp => h ⟨n - 2 * q, q, hp, hq, by omega⟩
  exact ⟨(n - 2 * q).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd (n - 2 * q),
    Nat.minFac_sq_le_self (by omega) hm⟩

/-- Cube-root zero-three-prime collapse: every integer `m ≥ 2` strictly below the cube of its least
prime factor (`m < m.minFac ^ 3`) is an almost-prime $P_2$ (`IsAlmostPrime2 m`), i.e., either prime
or an exact two-prime semiprime. -/
@[category API, AMS 11]
theorem isAlmostPrime2_of_lt_minFac_cube {m : ℕ} (hm : 2 ≤ m) (hcube : m < m.minFac ^ 3) :
    IsAlmostPrime2 m := by
  by_cases hmp : m.Prime
  · exact Or.inl hmp
  · right
    set q₁ := m.minFac
    have hq₁ : q₁.Prime := Nat.minFac_prime (by omega)
    have hdvd : q₁ ∣ m := Nat.minFac_dvd m
    have hsq : q₁ ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
    set q₂ := m / q₁
    have hmul : q₁ * q₂ = m := Nat.mul_div_cancel' hdvd
    have hq₁_pos : 0 < q₁ := hq₁.pos
    have hq₁_le_q₂ : q₁ ≤ q₂ := by
      have h1 : q₁ * q₁ ≤ q₁ * q₂ := by simpa [sq, hmul] using hsq
      exact Nat.le_of_mul_le_mul_left h1 hq₁_pos
    have hq₂_ge2 : 2 ≤ q₂ := le_trans hq₁.two_le hq₁_le_q₂
    have hq₂ : q₂.Prime := by
      by_contra hq₂_np
      set r := q₂.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hr_dvd_q₂ : r ∣ q₂ := Nat.minFac_dvd q₂
      have hr_sq : r ^ 2 ≤ q₂ := Nat.minFac_sq_le_self (by omega) hq₂_np
      have hr_dvd_m : r ∣ m := dvd_trans hr_dvd_q₂ ⟨q₁, by rw [mul_comm, hmul]⟩
      have hq₁_le_r : q₁ ≤ r := Nat.minFac_le_of_dvd hr.two_le hr_dvd_m
      have hq₁_sq_le_q₂ : q₁ ^ 2 ≤ q₂ := le_trans (Nat.pow_le_pow_left hq₁_le_r 2) hr_sq
      have hcube_le : q₁ ^ 3 ≤ m := by
        calc
          q₁ ^ 3 = q₁ * q₁ ^ 2 := by ring
          _ ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hq₁_sq_le_q₂
          _ = m := hmul
      omega
    exact ⟨q₁, q₂, hq₁, hq₂, hmul.symm⟩

/-- If `n` is not a Lemoine sum, then every prime shift `q` (`2 * q + 2 ≤ n`) whose complement
`n - 2 * q` lies above the cube-root roughness threshold (`n - 2 * q < (n - 2 * q).minFac ^ 3`)
forces `n - 2 * q` to be an exact two-prime semiprime. -/
@[category API, AMS 11]
theorem not_isLemoineSum_isSemiprime_of_lt_minFac_cube {n : ℕ} (h : ¬ IsLemoineSum n)
    {q : ℕ} (hq : q.Prime) (hq_lt : 2 * q + 2 ≤ n)
    (hcube : n - 2 * q < (n - 2 * q).minFac ^ 3) :
    IsSemiprime (n - 2 * q) := by
  have hm : ¬ (n - 2 * q).Prime := fun hp => h ⟨n - 2 * q, q, hp, hq, by omega⟩
  rcases isAlmostPrime2_of_lt_minFac_cube (by omega) hcube with hp | hsemi
  · exact (hm hp).elim
  · exact hsemi

/-- **Chen's linear almost-prime theorem for Lemoine representations (1973):** Every sufficiently
large odd integer can be written as $p + 2m$, where $p$ is prime and $m$ is an almost-prime $P_2$
(`IsAlmostPrime2 m`), and likewise as $m + 2q$ with $q$ prime and `IsAlmostPrime2 m`. -/
@[category research solved, AMS 11]
theorem chen_lemoine_almost_prime2 :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Odd n →
      (∃ p m : ℕ, p.Prime ∧ IsAlmostPrime2 m ∧ p + 2 * m = n) ∧
      (∃ m q : ℕ, IsAlmostPrime2 m ∧ q.Prime ∧ m + 2 * q = n) := by
  sorry

/-- **Zhi-Wei Sun's prime-plus-pronic conjecture (2008):** Every odd integer $n > 3$ can be written
as $p + m(m + 1)$ for some prime $p$ and some natural number $m$ (equivalently, $p + 2 T_m$ where
$T_m = m(m + 1)/2$ is a triangular number). -/
@[category research open, AMS 11]
theorem sun_prime_add_pronic_conjecture (n : ℕ) (hn : 3 < n) (odd : Odd n) :
    ∃ p m : ℕ, p.Prime ∧ p + m * (m + 1) = n := by
  sorry

end Lemoine
