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
# Least offsets giving primes after $(n+1)(n-1)!$

*References:*
- [A402414](https://oeis.org/A402414)
-/

@[expose] public section

namespace OeisA402414

/-- The first offset greater than one giving a prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ Nat.Prime ((n + 1) * (n - 1).factorial + k)}

@[category API, AMS 11]
theorem term (n k : ℕ)
    (h : 1 < k ∧ Nat.Prime ((n + 1) * (n - 1).factorial + k))
    (h' : ∀ i : Fin k, 1 < i.val → ¬ Nat.Prime ((n + 1) * (n - 1).factorial + i.val)) :
    a n = k := by
  apply IsLeast.csInf_eq
  refine ⟨h, fun i hi ↦ le_of_not_gt fun hlt ↦ ?_⟩
  exact h' ⟨i, hlt⟩ hi.1 hi.2

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := term _ _ (by decide) (by decide)

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := term _ _ (by decide) (by decide)

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := term _ _ (by decide) (by decide)

@[category test, AMS 11]
theorem a_4 : a 4 = 7 := term _ _ (by decide) (by decide)

@[category test, AMS 11]
theorem a_5 : a 5 = 5 := term _ _ (by decide) (by decide)

/-- "Conjecture: Every term is a prime." -/
@[category research open, AMS 11]
theorem prime_offset (n : ℕ) (hn : 1 ≤ n) : (a n).Prime := by
  sorry

end OeisA402414
