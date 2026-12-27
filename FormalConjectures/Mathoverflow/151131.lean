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
# Mathoverflow 151131: Concatenating powers of decimal digits and rationality

Let $\alpha = 0.a_1 a_2 a_3 \cdots$ be the decimal expansion of a real number
$\alpha \in [0, 1)$, where $a_i$ is the $i$-th decimal digit of $\alpha$. For a positive
integer $k$, let $\beta$ be the real number $0.{a_1}^k {a_2}^k {a_3}^k \cdots$ obtained by
concatenating the decimal expansions of the powers $a_1^k, a_2^k, a_3^k, \dots$. For example,
if $k = 2$ and $\alpha = 0.12345$, then $\beta = 0.1491625$.

For every even $k \geq 4$, is the following true?
$$\text{If } \beta \in \mathbb{Q}, \text{ then } \alpha \in \mathbb{Q}.$$

The asker proved that the answer is no for $k = 2$, with counterexample
$\alpha = 0.237237723777237777\cdots$, and that the answer is yes for every odd $k \geq 3$.

*References:*
- [mathoverflow/151131](https://mathoverflow.net/questions/151131).
-/

@[expose] public section

namespace Mathoverflow151131

/-- The $i$-th decimal digit of $\alpha$, for $i \geq 1$. -/
noncomputable def decimalDigit (α : ℝ) (i : ℕ) : ℕ :=
  ⌊α * (10 : ℝ) ^ i⌋₊ % 10

/-- The number of decimal digits of $m$, counting $0$ as having one digit. -/
def decimalLength (m : ℕ) : ℕ :=
  max 1 (Nat.digits 10 m).length

/--
The number of decimal places occupied by the concatenation of
$a_1^k, \dots, a_i^k$.
-/
noncomputable def concatLength (α : ℝ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => concatLength α k i + decimalLength (decimalDigit α (i + 1) ^ k)

/--
The number $\beta = 0.{a_1}^k {a_2}^k {a_3}^k \cdots$ obtained by concatenating the decimal
expansions of $a_i^k$, where $a_i$ is the $i$-th decimal digit of $\alpha$.
-/
noncomputable def concatPowers (α : ℝ) (k : ℕ) : ℝ :=
  ∑' i : ℕ, ((decimalDigit α (i + 1) ^ k : ℕ) : ℝ) / (10 : ℝ) ^ concatLength α k (i + 1)

/--
For every even $k \geq 4$, if $\beta = 0.{a_1}^k {a_2}^k {a_3}^k \cdots$ is rational, must
$\alpha = 0.a_1 a_2 a_3 \cdots$ be rational?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_151131 :
    ∀ k : ℕ, Even k → 4 ≤ k →
      ∀ α : ℝ, 0 ≤ α → α < 1 →
        concatPowers α k ∈ Set.range ((↑) : ℚ → ℝ) →
          α ∈ Set.range ((↑) : ℚ → ℝ) := by
  sorry

end Mathoverflow151131
