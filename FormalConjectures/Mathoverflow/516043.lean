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
# Mathoverflow 516043

Do there exist two finite, disjoint, nonempty sets $A,B$ of positive integers such that
$$\sum_{n\in A}\frac{1}{n^{\sqrt{2}}}=\sum_{n\in B}\frac{1}{n^{\sqrt{2}}}?$$
As noted in a comment on the source by Will Sawin, the existence of such sets would contradict
Schanuel's conjecture. The question concerns only finite sums.

*References:*
- [mathoverflow/516043](https://mathoverflow.net/questions/516043), asked by user
  [*Euro Vidal Sampaio*](https://mathoverflow.net/users/547394/euro-vidal-sampaio).
-/

@[expose] public section

namespace Mathoverflow516043

/-- Are there finite, disjoint, nonempty sets $A,B$ of positive integers for which the sums of
$n^{-\sqrt{2}}$ over $A$ and over $B$ are equal?

The answer is no: this follows from Schanuel's conjecture (proved in Lean 4 in
`openai/math@0a7d702b`, independently verified at `https://math.mit.edu/~drew/schanuel/`), with
a verbatim Lean 4 disproof verified in
`https://github.com/Magicalliuning/mathoverflow-516043-lean` (commit `ae21db7`). -/
@[category research solved, question, AMS 11]
theorem mathoverflow_516043 :
    ¬ ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (∑ n ∈ A, 1 / (n : ℝ) ^ Real.sqrt 2) = ∑ n ∈ B, 1 / (n : ℝ) ^ Real.sqrt 2 := by
  sorry

/-- For the exponent $2$, the distinct sets $\{1\}$ and $\{2,3\}$ satisfy
$2^{-2}+3^{-2}<1^{-2}$. -/
@[category test, AMS 11]
theorem mathoverflow_516043.test_squares :
    (∑ n ∈ ({2, 3} : Finset ℕ), 1 / (n : ℚ) ^ 2) < ∑ n ∈ ({1} : Finset ℕ), 1 / (n : ℚ) ^ 2 := by
  norm_num

end Mathoverflow516043
