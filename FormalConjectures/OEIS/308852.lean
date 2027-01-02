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
# OEIS A308852

A tetrahedral number is of the form $m(m+1)(m+2)/6$ for some integer $m \ge 1$.
A factorial number is of the form $n!$ for some integer $n \ge 0$.
It is an open problem whether there are only finitely many positive integers that are
simultaneously tetrahedral and factorial. For example, 1 and 120 belong to this set.

*References:*
- [OEIS A308852](https://oeis.org/A308852)
-/

@[expose] public section

namespace OeisA308852

/-- The $m$-th tetrahedral number $m(m+1)(m+2)/6$. -/
def tetrahedral (m : ℕ) : ℕ := m * (m + 1) * (m + 2) / 6

/-- The set of positive integers that are both tetrahedral numbers and factorial numbers is finite. -/
@[category research open, question, AMS 11]
theorem oeis_A308852 :
    {t : ℕ | 0 < t ∧ (∃ m, t = m * (m + 1) * (m + 2) / 6) ∧ (∃ n, t = Nat.factorial n)}.Finite := by
  sorry

/-- 1 is both a tetrahedral number and a factorial number. -/
@[category test, AMS 11]
theorem test_one_in_set :
    1 ∈ ({t : ℕ | 0 < t ∧ (∃ m, t = m * (m + 1) * (m + 2) / 6) ∧ (∃ n, t = Nat.factorial n)}) := by
  exact ⟨by decide, ⟨1, rfl⟩, ⟨1, rfl⟩⟩

/-- 120 is both a tetrahedral number and a factorial number. -/
@[category test, AMS 11]
theorem test_one_hundred_twenty_in_set :
    120 ∈ ({t : ℕ | 0 < t ∧ (∃ m, t = m * (m + 1) * (m + 2) / 6) ∧ (∃ n, t = Nat.factorial n)}) := by
  exact ⟨by decide, ⟨8, rfl⟩, ⟨5, rfl⟩⟩

end OeisA308852
