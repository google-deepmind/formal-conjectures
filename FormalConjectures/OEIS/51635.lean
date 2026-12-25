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
# Consecutive pairs of weak primes

A prime $p_n$ is a *weak prime* (Erdős called such primes *early primes*) if it is less than the
average of its two neighbours, that is $2 p_n < p_{n-1} + p_{n+1}$. OEIS A051635 lists the weak
primes, beginning with $3, 7, 13, 19, 23, 31, \dots$. Erdős conjectured that there are infinitely
many pairs of consecutive primes that are both weak, and offered prizes for a proof or a disproof.

*References:*
- [A051635](https://oeis.org/A051635)
- [Wikipedia, Strong prime](https://en.wikipedia.org/wiki/Strong_prime)
-/

@[expose] public section

namespace OeisA51635

/--
The prime $p$ is a *weak prime* if $q < p < r$, where $q$ and $r$ are the primes immediately
before and after $p$, and $2p < q + r$.
-/
def IsWeakPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < p ∧ p < r ∧
    (∀ s : ℕ, q < s → s < p → ¬ s.Prime) ∧
    (∀ s : ℕ, p < s → s < r → ¬ s.Prime) ∧
    2 * p < q + r

/-- $3$ is a weak prime, since $2 \cdot 3 < 2 + 5$. -/
@[category test, AMS 11]
theorem isWeakPrime_three : IsWeakPrime 3 := by
  refine ⟨by norm_num, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, by norm_num⟩
  · intro s h1 h2; omega
  · intro s h1 h2; have : s = 4 := by omega
    subst this
    norm_num

/-- $19$ is a weak prime, since $2 \cdot 19 < 17 + 23$. -/
@[category test, AMS 11]
theorem isWeakPrime_nineteen : IsWeakPrime 19 := by
  refine ⟨by norm_num, 17, 23, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, by norm_num⟩
  · intro s h1 h2; have : s = 18 := by omega
    subst this
    norm_num
  · intro s h1 h2; have : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num

/-- $23$ is a weak prime, since $2 \cdot 23 < 19 + 29$. -/
@[category test, AMS 11]
theorem isWeakPrime_twenty_three : IsWeakPrime 23 := by
  refine ⟨by norm_num, 19, 29, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, by norm_num⟩
  · intro s h1 h2; have : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  · intro s h1 h2; have : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- $5$ is not a weak prime, since $2 \cdot 5 = 3 + 7$. -/
@[category test, AMS 11]
theorem not_isWeakPrime_five : ¬ IsWeakPrime 5 := by
  rintro ⟨-, q, r, hq, hr, hqp, hpr, hleft, hright, hlt⟩
  have hq3 : q = 3 := by
    have hq2 : 2 ≤ q := hq.two_le
    interval_cases q
    · exact absurd (hleft 3 (by norm_num) (by norm_num)) (by norm_num)
    · rfl
    · exact absurd hq (by norm_num)
  have hr7 : r = 7 := by
    by_contra hne
    have h7 : 7 < r := by
      by_contra hle
      push Not at hle
      have hr6 : 6 ≤ r := by omega
      interval_cases r
      · exact absurd hr (by norm_num)
      · exact hne rfl
    exact hright 7 (by norm_num) h7 (by norm_num)
  omega

/--
Erdős's conjecture: there are infinitely many pairs of consecutive primes that are both weak
primes. Here $r$ is the prime immediately following the weak prime $p$.
-/
@[category research open, AMS 11]
theorem conjecture :
    Set.Infinite {p : ℕ | IsWeakPrime p ∧ ∃ r : ℕ, IsWeakPrime r ∧ p < r ∧
      ∀ s : ℕ, p < s → s < r → ¬ s.Prime} := by
  sorry

end OeisA51635
