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
# Two base-two pseudoprimes in a single prime gap

List the primes $p$ such that at least two composite numbers $m$ strictly
between $p$ and the next prime satisfy $2^{m-1}\equiv 1\pmod m$.

*References:*
- [A359490](https://oeis.org/A359490)
-/

@[expose] public section

namespace OeisA359490

/-- Membership witnessed by two distinct base-two pseudoprimes $x<y$
with no prime in $(p,y]$. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ ∃ x y : ℕ, p < x ∧ x < y ∧
    (∀ m ∈ Finset.Ioc p y, ¬ m.Prime) ∧
    2 ^ (x - 1) % x = 1 ∧ 2 ^ (y - 1) % y = 1

@[category test, AMS 11]
theorem a_1 : A 4363 := by
  set_option exponentiation.threshold 4370 in
    refine ⟨by norm_num, 4369, 4371, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  intro m hm
  rw [Finset.mem_Ioc] at hm
  obtain ⟨hl, hu⟩ := hm
  interval_cases m <;> norm_num

@[category test, AMS 11]
theorem a_2 : A 13729 := by
  set_option exponentiation.threshold 13746 in
    refine ⟨by norm_num, 13741, 13747, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  intro m hm
  rw [Finset.mem_Ioc] at hm
  obtain ⟨hl, hu⟩ := hm
  interval_cases m <;> norm_num

@[category test, AMS 11]
theorem a_3 : A 31607 := by
  set_option exponentiation.threshold 31620 in
    refine ⟨by norm_num, 31609, 31621, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  intro m hm
  rw [Finset.mem_Ioc] at hm
  obtain ⟨hl, hu⟩ := hm
  interval_cases m <;> norm_num

/--
"Is this sequence infinite?"
-/
@[category research open, question, AMS 11]
theorem infinite_prime_gaps : Set.Infinite {p | A p} := by
  sorry

end OeisA359490
