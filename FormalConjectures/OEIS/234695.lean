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
public import FormalConjectures.OEIS.«234694»

/-!
# Primes $p$ for which the $p$-th prime minus $p$ plus one is prime

Writing $p_k$ for the $k$-th prime, the sequence lists the primes $p$ for which
$p_p - p + 1$ is also prime. Its first terms are $2, 3, 5, 7, 13$.

*References:*
- [A234695](https://oeis.org/A234695)
- [A234694](https://oeis.org/A234694)
-/

@[expose] public section

namespace OeisA234695

/-- Both $p$ and $p_p - p + 1$ are prime. The $p$-th prime has index $p-1$ in `Nat.nth`. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ (Nat.nth Nat.Prime (p - 1) - p + 1).Prime

@[category test, AMS 11]
theorem a_2 : A 2 := by norm_num [A]

@[category test, AMS 11]
theorem a_3 : A 3 := by norm_num [A]

@[category test, AMS 11]
theorem a_5 : A 5 := by norm_num [A]

@[category test, AMS 11]
theorem a_7 : A 7 := by norm_num [A]

@[category test, AMS 11]
theorem a_11 : ¬ A 11 := by norm_num [A]

@[category test, AMS 11]
theorem a_13 : A 13 := by norm_num [A]

/-- Part (i) of Sun's conjecture in [A234694] implies infinitude in [A234695].
Each representation counted by A234694 at $n$ gives a prime $p > n$. -/
@[category API, AMS 11]
theorem infinite_of_a234694 (h : ∀ n > 9, 0 < OeisA234694.a n) :
    {p | A p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  have hpos := h (m + 10) (by omega)
  unfold OeisA234694.a at hpos
  obtain ⟨k, hk, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  rw [Finset.mem_Ico] at hk
  refine ⟨k + Nat.nth Nat.Prime (m + 10 - k - 1), ?_, ?_⟩
  · simpa [A] using hp
  · have := Nat.add_two_le_nth_prime (m + 10 - k - 1)
    omega

/--
"By the conjecture in A234694, this sequence should have infinitely many terms."
— Zhi-Wei Sun, [A234695].
-/
@[category research open, AMS 11]
theorem infinite : {p | A p}.Infinite := by
  sorry

end OeisA234695
