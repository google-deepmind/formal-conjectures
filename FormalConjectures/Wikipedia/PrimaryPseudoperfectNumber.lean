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
# Infinitely many primary pseudoperfect numbers

A primary pseudoperfect number is an integer $n \ge 2$ satisfying the Egyptian fraction equation
$$\frac{1}{n} + \sum_{p \mid n} \frac{1}{p} = 1,$$
where the sum runs over all distinct prime divisors $p$ of $n$. Equivalently,
$1 + \sum_{p \mid n} \frac{n}{p} = n$.

The first few primary pseudoperfect numbers are $2, 6, 42, 1806, 47058, 2214502422, \dots$
(OEIS A054377). It is an open problem whether there are infinitely many primary pseudoperfect
numbers.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Primary_pseudoperfect_number)
- [OEIS A054377](https://oeis.org/A054377)
- W. Butske, L. M. Jaje, and D. R. Mayernik (2000), *On the equation
  $\sum_{p \mid N} \frac{1}{p} + \frac{1}{N} = 1$, pseudoperfect numbers, and perfectly weighted
  graphs*, Math. Comp. 69, 407–420.
-/

@[expose] public section

namespace PrimaryPseudoperfectNumber

/-- A natural number $n$ is *primary pseudoperfect* if $n \ge 2$ and
$$\frac{1}{n} + \sum_{p \mid n} \frac{1}{p} = 1,$$
where the sum runs over all distinct prime divisors $p$ of $n$. -/
def IsPrimaryPseudoperfect (n : ℕ) : Prop :=
  2 ≤ n ∧ (1 : ℚ) / (n : ℚ) + ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) = 1

@[category test, AMS 11]
theorem not_isPrimaryPseudoperfect_one : ¬ IsPrimaryPseudoperfect 1 := by
  rintro ⟨h, -⟩
  omega

@[category test, AMS 11]
theorem isPrimaryPseudoperfect_two : IsPrimaryPseudoperfect 2 := by
  refine ⟨le_rfl, ?_⟩
  have hpf : (2 : ℕ).primeFactors = {2} := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      exact ((Nat.dvd_prime (by norm_num)).mp hdvd).resolve_left hp.ne_one
    · rintro rfl
      exact ⟨by norm_num, dvd_refl 2, by norm_num⟩
  rw [hpf, Finset.sum_singleton]
  norm_num

@[category test, AMS 11]
theorem not_isPrimaryPseudoperfect_three : ¬ IsPrimaryPseudoperfect 3 := by
  rintro ⟨-, h⟩
  have hpf : (3 : ℕ).primeFactors = {3} := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      exact ((Nat.dvd_prime (by norm_num)).mp hdvd).resolve_left hp.ne_one
    · rintro rfl
      exact ⟨by norm_num, dvd_refl 3, by norm_num⟩
  rw [hpf, Finset.sum_singleton] at h
  norm_num at h

@[category test, AMS 11]
theorem isPrimaryPseudoperfect_six : IsPrimaryPseudoperfect 6 := by
  refine ⟨by norm_num, ?_⟩
  have hprime : ∀ p : ℕ, p.Prime → p.primeFactors = {p} := by
    intro p hp
    ext q
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hdvd, -⟩
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left hq.ne_one
    · rintro rfl
      exact ⟨hp, dvd_refl _, hp.ne_zero⟩
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      hprime 2 (by norm_num), hprime 3 (by norm_num)]
    ext p
    simp
  rw [hpf, Finset.sum_pair (by norm_num)]
  norm_num

@[category test, AMS 11]
theorem isPrimaryPseudoperfect_fortyTwo : IsPrimaryPseudoperfect 42 := by
  refine ⟨by norm_num, ?_⟩
  have hprime : ∀ p : ℕ, p.Prime → p.primeFactors = {p} := by
    intro p hp
    ext q
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hdvd, -⟩
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left hq.ne_one
    · rintro rfl
      exact ⟨hp, dvd_refl _, hp.ne_zero⟩
  have hpf : (42 : ℕ).primeFactors = {2, 3, 7} := by
    calc (42 : ℕ).primeFactors
      _ = (2 * (3 * 7) : ℕ).primeFactors := by
          rw [show (42 : ℕ) = 2 * (3 * 7) by norm_num]
      _ = (2 : ℕ).primeFactors ∪ (3 * 7 : ℕ).primeFactors :=
          Nat.primeFactors_mul (by norm_num) (by norm_num)
      _ = (2 : ℕ).primeFactors ∪ ((3 : ℕ).primeFactors ∪ (7 : ℕ).primeFactors) := by
          rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
      _ = {2} ∪ ({3} ∪ {7}) := by
          rw [hprime 2 (by norm_num), hprime 3 (by norm_num), hprime 7 (by norm_num)]
      _ = {2, 3, 7} := by
          ext p
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rw [hpf, Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
  norm_num

/--
There are infinitely many primary pseudoperfect numbers.

A primary pseudoperfect number is an integer $n \ge 2$ satisfying
$\frac{1}{n} + \sum_{p \mid n} \frac{1}{p} = 1$, where the sum runs over all distinct prime
divisors $p$ of $n$.
-/
@[category research open, AMS 11]
theorem infinitely_many_primary_pseudoperfect :
    {n : ℕ | IsPrimaryPseudoperfect n}.Infinite := by
  sorry

end PrimaryPseudoperfectNumber
