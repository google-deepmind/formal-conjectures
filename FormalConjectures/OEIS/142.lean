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
# Factorial numbers

The factorials start at $0! = 1$ and satisfy $(n+1)! = (n+1)n!$. The triangular numbers
are $T_k = k(k+1)/2$ for nonnegative integers $k$.

*References:*
- [A000142](https://oeis.org/A000142)
- [A000217](https://oeis.org/A000217)
-/

@[expose] public section

namespace OeisA142

/-- The factorial $n!$. -/
def a (n : ℕ) : ℕ := n.factorial

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 6 := rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 24 := rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 120 := rfl

@[category test, AMS 11]
theorem a_succ (n : ℕ) : a (n + 1) = (n + 1) * a n := Nat.factorial_succ n

/-- The three factorial values occur at triangular indices $1$, $3$ and $15$. -/
@[category test, AMS 11]
theorem triangular_examples :
    (a 0).IsTriangular ∧ (a 3).IsTriangular ∧ (a 5).IsTriangular :=
  ⟨⟨1, rfl⟩, ⟨3, rfl⟩, ⟨15, rfl⟩⟩

/-- The factorial $2!$ lies strictly between $T_1$ and $T_2$. -/
@[category test, AMS 11]
theorem not_triangular_two_factorial : ¬ (a 2).IsTriangular := by
  rintro ⟨k, h⟩
  change 2 = k * (k + 1) / 2 at h
  have hk : k < 2 := by
    by_contra! hk
    have hmul : 6 ≤ k * (k + 1) := Nat.mul_le_mul hk (Nat.succ_le_succ hk)
    omega
  interval_cases k <;> norm_num at h

/--
"Conjecturally, 1, 6, and 120 are the only numbers which are both triangular and factorial."
- Christopher M. Tomaszewski, Mar 30 2005
-/
@[category research open, AMS 11]
theorem triangular_factorials (n : ℕ) :
    (a n).IsTriangular ↔ a n = 1 ∨ a n = 6 ∨ a n = 120 := by
  sorry

end OeisA142
