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
# Mathoverflow 383413: Transcendence of two series built from initial primes

Let $p_n$ denote the $n$-th prime. Zhi-Wei Sun asked whether
$\sum_{n\ge 1}1/(p_1+\cdots+p_n)$ and $\sum_{n\ge 1}1/(p_1\cdots p_n)$ are transcendental, and,
more weakly, whether they are irrational. The irrationality of the second series is known, as
noted in the comments, so only the irrationality of the first is included.

*References:*
- [mathoverflow/383413](https://mathoverflow.net/questions/383413).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A122989](https://oeis.org/A122989).
-/

@[expose] public section

namespace Mathoverflow383413

/-- The reciprocal of the sum of the first $n+1$ primes. -/
noncomputable def sumTerm (n : ℕ) : ℝ :=
  1 / ∑ k ∈ Finset.range (n + 1), (Nat.nth Nat.Prime k : ℝ)

/-- The reciprocal of the product of the first $n+1$ primes. -/
noncomputable def prodTerm (n : ℕ) : ℝ :=
  1 / ∏ k ∈ Finset.range (n + 1), (Nat.nth Nat.Prime k : ℝ)

/-- Are both $\sum_{n\ge 1}1/(p_1+\cdots+p_n)$ and $\sum_{n\ge 1}1/(p_1\cdots p_n)$
transcendental? -/
@[category research open, question, AMS 11]
theorem mathoverflow_383413 :
    ∃ c₁ c₂ : ℝ, HasSum sumTerm c₁ ∧ HasSum prodTerm c₂ ∧
      Transcendental ℚ c₁ ∧ Transcendental ℚ c₂ := by
  sorry

/-- Is $\sum_{n\ge 1}1/(p_1+\cdots+p_n)$ irrational? -/
@[category research open, question, AMS 11]
theorem mathoverflow_383413.variants.irrational :
    ∃ c₁ : ℝ, HasSum sumTerm c₁ ∧ Irrational c₁ := by
  sorry

end Mathoverflow383413
