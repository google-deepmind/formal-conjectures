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
# Sums of a prime and a squarefree semiprime

The sequence counts representations of $n$ as a prime plus a product of two distinct primes.
The prime summand may also be one of the factors, as in $8=2+2\cdot3$.

*References:*
- [A282192](https://oeis.org/A282192)
- [A006881](https://oeis.org/A006881)
-/

@[expose] public section

namespace OeisA282192

/-- Count each representation once by its prime summand $p \le n$. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p =>
    p.Prime ∧ (n - p).IsSemiprime ∧ Squarefree (n - p)).card

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by decide +kernel

/-- The split $6=2+4$ fails because $4$ is a prime square. -/
@[category test, AMS 11]
theorem a_6 : a 6 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 1 := by decide +kernel

/-- The possible prime summands are $2,3,7,11$. -/
@[category test, AMS 11]
theorem a_17 : a 17 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_30 : a 30 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_31 : a 31 = 2 := by decide +kernel

/-- Positivity is equivalent to the existence of the required additive decomposition. -/
@[category API, AMS 11]
theorem a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ p q : ℕ, n = p + q ∧ p.Prime ∧ q.IsSemiprime ∧ Squarefree q := by
  rw [a, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, n - p, by omega, h⟩
  · rintro ⟨p, q, rfl, h⟩
    exact ⟨p, by omega, by simpa only [Nat.add_sub_cancel_left] using h⟩

/-- "Conjecture: a(n) > 0 for all n > 30." -/
@[category research open, AMS 11]
theorem prime_squarefree_semiprime_sums : ∀ n : ℕ, 30 < n → 0 < a n := by
  sorry

end OeisA282192
