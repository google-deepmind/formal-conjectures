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
# Mathoverflow 515025: Odd integers as sums of three primes with bounded gaps

Let $B$ be the set of primes $p$ for which there is another prime $q\ne p$ with
$|p-q|\le 246$. The bounded-gap theorem implies that $B$ is infinite.
The question is whether every sufficiently large odd natural number is a sum of three elements
of $B$. Repetitions are allowed.

*References:*
- [mathoverflow/515025](https://mathoverflow.net/questions/515025).
- Asked by [*Daniel Tinebra*](https://mathoverflow.net/users/567776/daniel-tinebra).
-/

@[expose] public section

namespace Mathoverflow515025

/-- The primes that have a distinct prime within distance $246$. -/
def B : Set ℕ :=
  {p | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ |(p : ℤ) - (q : ℤ)| ≤ 246}

/-- Is every sufficiently large odd natural number a sum of three primes from $B$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515025 :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p₁ ∈ B, ∃ p₂ ∈ B, ∃ p₃ ∈ B, N = p₁ + p₂ + p₃ := by
  sorry

end Mathoverflow515025
