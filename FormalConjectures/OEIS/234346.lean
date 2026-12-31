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
# Primes of the form $3^k + 3^m - 1$

The sequence lists primes of this form for positive exponents $k$ and $m$.

*References:*
- [A234346](https://oeis.org/A234346)
-/

@[expose] public section

namespace OeisA234346

/-- Primes of the form $a^k + a^m - 1$ with both exponents positive. -/
def IsPrimeOfForm (a p : ℕ) : Prop :=
  p.Prime ∧ ∃ k > 0, ∃ m > 0, p = a ^ k + a ^ m - 1

/-- Membership in the sequence for base $3$. -/
def A (p : ℕ) : Prop := IsPrimeOfForm 3 p

@[category test, AMS 11]
theorem a_5 : A 5 := by
  exact ⟨by decide, 1, by decide, 1, by decide, rfl⟩

@[category test, AMS 11]
theorem a_11 : A 11 := by
  exact ⟨by decide, 2, by decide, 1, by decide, rfl⟩

@[category test, AMS 11]
theorem a_17 : A 17 := by
  exact ⟨by decide, 2, by decide, 2, by decide, rfl⟩

@[category test, AMS 11]
theorem a_29 : A 29 := by
  exact ⟨by decide, 3, by decide, 1, by decide, rfl⟩

@[category test, AMS 11]
theorem a_53 : A 53 := by
  exact ⟨by decide, 3, by decide, 3, by decide, rfl⟩

/--
"Conjecture: For any integer $a > 1$, there are infinitely many primes of the form
$a^k + a^m - 1$, where $k$ and $m$ are positive integers." — Zhi-Wei Sun, [A234346].
-/
@[category research open, AMS 11]
theorem infinite_primes_of_form (a : ℕ) (ha : 1 < a) :
    {p | IsPrimeOfForm a p}.Infinite := by
  sorry

end OeisA234346
