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
# A greedy sequence of composites with a prime sum

Starting with the empty product $1$, choose the least composite integer
larger than every previous term whose sum with the product of all previous
terms is prime. Thus the first term is $4$. We describe the sequence by membership.

*References:*
- [A398436](https://oeis.org/A398436)
-/

@[expose] public section

namespace OeisA398436

/-- Product of the selected terms strictly below $c$. Scanning in increasing
order implements the least-candidate rule. -/
def productBefore : ℕ → ℕ
  | 0 => 1
  | c + 1 =>
    let p := productBefore c
    if 1 < c ∧ ¬ c.Prime ∧ (p + c).Prime then p * c else p

/-- Membership in the increasing sequence. -/
def A (c : ℕ) : Prop :=
  1 < c ∧ ¬ c.Prime ∧ (productBefore c + c).Prime

@[category test, AMS 11]
theorem a_1 : A 4 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_2 : A 9 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_3 : A 25 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_4 : A 77 := by unfold A; decide +kernel

/--
Davide Rotondo's conjecture for A398436:
"Conjecture: $a(n)$ is always semiprime."
We count prime factors with multiplicity.
-/
@[category research open, AMS 11]
theorem all_semiprime : ∀ c, A c → c.primeFactorsList.length = 2 := by
  sorry

end OeisA398436
