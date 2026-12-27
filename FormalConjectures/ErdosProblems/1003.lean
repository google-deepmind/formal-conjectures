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
# Erdős Problem 1003

*References:*
- [erdosproblems.com/1003](https://www.erdosproblems.com/1003)
- [OEIS A001274](https://oeis.org/A001274)
-/

@[expose] public section

namespace Erdos1003

open scoped Nat
open Filter

/--
Are there infinitely many solutions to $\phi(n) = \phi(n+1)$, where $\phi$ is the Euler totient
function?

See [OEIS A001274](https://oeis.org/A001274).
-/
@[category research open, question, AMS 11]
theorem erdos_1003 : Set.Infinite {n | φ n = φ (n + 1)} := by
  sorry

/--
Erdős [Er85e] says that, presumably, for every $k \geq 1$ the equation
$$\phi(n) = \phi(n+1) = \cdots = \phi (n+k)$$ has infinitely many solutions.

[Er85e] Erdős, P., _Some problems and results in number theory_. Number theory and combinatorics. Japan 1984 (Tokyo, Okayama and Kyoto, 1984) (1985), 65-87.
-/
@[category research open, question, AMS 11]
theorem erdos_1003.variants.Icc :
    ∀ k ≥ 1, {n | ∀ i ∈ Set.Icc 1 k, φ n = φ (n + i)}.Infinite := by
  sorry

/--
Erdős, Pomerance, and Sárközy [EPS87] proved that for all large $x$, the number
of $n \leq x$ with $\phi(n) = \phi(n+1)$ is at most $$\frac{x}{\exp((\log x)^{1/3})}$$.

[EPS87] Erd\H os, Paul and Pomerance, Carl and S\'ark\"ozy, Andr\'as, _On locally repeated values of certain arithmetic functions_. {II}. Proc. Amer. Math. Soc. (1987), 1--7.
-/
@[category research solved, AMS 11]
theorem erdos_1003.variants.eps87 :  ∀ᶠ x in atTop,
    {(n : ℕ) | (n ≤ x) ∧ φ n = φ (n + 1)}.ncard ≤
      x / Real.exp ((x.log) ^ ((1 : ℝ) / 3)) := by
  sorry

/--
Fermat-product construction: if $2^{2^i} + 1$ is prime for every $i < m$, then
$\phi(2^{2^m} - 1) = \phi(2^{2^m})$.
-/
@[category textbook, AMS 11]
theorem erdos_1003_fermat_product {m : ℕ}
    (h : ∀ i < m, Nat.Prime (2 ^ (2 ^ i) + 1)) :
    φ (2 ^ (2 ^ m) - 1) = φ (2 ^ (2 ^ m)) := by
  have hmain : ∀ k, (∀ i < k, Nat.Prime (2 ^ (2 ^ i) + 1)) →
      φ (2 ^ (2 ^ k) - 1) = 2 ^ (2 ^ k - 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      set a := 2 ^ (2 ^ k)
      have ha2 : 2 ≤ a := Nat.le_self_pow (by positivity) 2
      have hsq : 2 ^ (2 ^ (k + 1)) - 1 = (a - 1) * (a + 1) := by
        have haa : 2 ^ (2 ^ (k + 1)) = a * a := by
          rw [pow_succ, pow_mul, sq]
        rw [haa]
        have : a * a = (a - 1) * (a + 1) + 1 := by
          zify [show 1 ≤ a by omega]; ring
        omega
      have hcop : Nat.Coprime (a - 1) (a + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd2 : Nat.gcd (a - 1) (a + 1) ∣ 2 := by
          have h1 := Nat.gcd_dvd_left (a - 1) (a + 1)
          have h2 := Nat.gcd_dvd_right (a - 1) (a + 1)
          have hsub : (a + 1) - (a - 1) = 2 := by omega
          rw [← hsub]
          exact Nat.dvd_sub h2 h1
        have hodd : ¬ 2 ∣ a - 1 := by
          have h2a : 2 ∣ a := dvd_pow_self 2 (by positivity)
          omega
        rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
        · exact h1
        · exact absurd (h2 ▸ Nat.gcd_dvd_left (a - 1) (a + 1)) hodd
      have hp : Nat.Prime (a + 1) := hk k (Nat.lt_succ_self k)
      rw [hsq, Nat.totient_mul hcop, ih (fun i hi => hk i (Nat.lt_succ_of_lt hi)),
        Nat.totient_prime hp, Nat.add_sub_cancel, ← pow_add]
      congr 1
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
  rw [hmain m h, Nat.totient_prime_pow Nat.prime_two (by positivity)]
  simp

/-- Small witnesses for Erdős Problem 1003: $n = 1, 3, 15$ satisfy $\phi(n) = \phi(n + 1)$. -/
@[category test, AMS 11]
theorem erdos_1003_small_witnesses :
    φ 1 = φ 2 ∧ φ 3 = φ 4 ∧ φ 15 = φ 16 := by
  refine ⟨by simp, ?_, ?_⟩
  · simpa using erdos_1003_fermat_product (m := 1) (fun i hi => by
      interval_cases i; norm_num)
  · simpa using erdos_1003_fermat_product (m := 2) (fun i hi => by
      interval_cases i <;> norm_num)

/--
Mersenne-prime obstruction: for $k \ge 3$ with $2^k - 1$ prime, $\phi(2^k - 1) \ne \phi(2^k)$.
-/
@[category textbook, AMS 11]
theorem erdos_1003_mersenne_obstruction {k : ℕ} (hk : 3 ≤ k)
    (hp : Nat.Prime (2 ^ k - 1)) :
    φ (2 ^ k - 1) ≠ φ (2 ^ k) := by
  rw [Nat.totient_prime hp, Nat.totient_prime_pow Nat.prime_two (by omega)]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ, mul_comm]
  have hge : 4 ≤ 2 ^ (k - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Erdos1003
