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
# Consecutive primes whose sum is one more than a square

*References:*
- [A403062](https://oeis.org/A403062)
-/

@[expose] public section

namespace OeisA403062

open Filter Topology

/-- The smaller prime $p$ belongs to a consecutive pair summing to $s$. -/
def StartsPair (p s : ℕ) : Prop :=
  ∃ q : ℕ, p + q = s ∧ p.Prime ∧ q.Prime ∧ p < q ∧ ∀ i : Fin (q - p - 1), ¬ Nat.Prime (p + 1 + i.val)

/-- Smaller primes in the sequence. -/
def A (p : ℕ) : Prop := ∃ k : ℕ, StartsPair p (k ^ 2 + 1)

@[category test, AMS 11]
theorem a_1 : A 2 := by
  refine ⟨2, 3, by decide, by norm_num, by norm_num, by decide, ?_⟩
  intro i
  fin_cases i

@[category test, AMS 11]
theorem a_2 : A 5507 := by
  refine ⟨105, 5519, by decide, by norm_num, by norm_num, by decide, ?_⟩
  intro i
  fin_cases i <;> norm_num

@[category test, AMS 11]
theorem a_3 : A 6607 := by
  refine ⟨115, 6619, by decide, by norm_num, by norm_num, by decide, ?_⟩
  intro i
  fin_cases i <;> norm_num

@[category test, AMS 11]
theorem a_4 : A 20599 := by
  refine ⟨203, 20611, by decide, by norm_num, by norm_num, by decide, ?_⟩
  intro i
  fin_cases i <;> norm_num

@[category test, AMS 11]
theorem a_5 : A 22679 := by
  refine ⟨213, 22691, by decide, by norm_num, by norm_num, by decide, ?_⟩
  intro i
  fin_cases i <;> norm_num

open Classical in
/-- Count indices, rather than pairs of primes. -/
noncomputable def count (f : ℕ → ℕ) (K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter fun k ↦ ∃ p, StartsPair p (f k)).card

/-- Truncate the Euler product at $N$. -/
noncomputable def partialProduct (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range (N + 1) with p.Prime ∧ p % 4 = 3,
    (p : ℝ) * (p - 2 : ℝ) / ((p - 1 : ℝ) ^ 2 + 1)

/--
"Conjecture: let $C_-(K)$ and $C_+(K)$ be the numbers of $k \le K$ such that $k^2 + 1$
(resp. $k^2 - 1$) is the sum of two consecutive primes. Then $C_-(K)/C_+(K) \to
\mathrm{A403063} = 0.546077\ldots =
\prod_{p \text{ prime},\,p \equiv 3 \pmod{4}} \frac{p(p-2)}{(p-1)^2+1}$."
-/
@[category research open, AMS 11]
theorem ratio_limit :
    ∃ c : ℝ, Tendsto partialProduct atTop (𝓝 c) ∧
      Tendsto (fun K ↦ (count (fun k ↦ k ^ 2 + 1) K : ℝ) /
        count (fun k ↦ k ^ 2 - 1) K) atTop (𝓝 c) := by
  sorry

end OeisA403062
