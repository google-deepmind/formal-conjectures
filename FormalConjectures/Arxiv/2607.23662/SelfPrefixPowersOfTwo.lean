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
# Powers of two that begin with their exponent

Let `S` be the set of positive integers `m` such that the decimal expansion of $2^m$ begins with
the decimal expansion of `m`, that is, $m \cdot 10^k \le 2^m < (m + 1) \cdot 10^k$ for some
$k \ge 0$. The first elements are $6$, $10$ and $1542$, and this set is recorded as OEIS A100129 and
was studied by van de Lune.

Computations suggest that `S` is infinite and that the number of elements of `S` up to `X` is
asymptotic to $\log_{10} X$, but neither assertion is known. The paper proves partial results for
the general condition $m \cdot b^k \le c^m < (m + 1) \cdot b^k$ and states that the infinitude of
`S` and the logarithmic law remain open.

*Reference:* [arxiv/2607.23662](https://arxiv.org/abs/2607.23662)
**Self-Referential Leading Digits of Exponential Sequences:
Arithmetic Structure and Certified Search**
by *Zihang Fang*
-/

@[expose] public section

namespace Arxiv.«2607.23662»

open Filter Asymptotics

/-- The positive integers `m` such that the decimal expansion of $2^m$ begins with the decimal
expansion of `m`. -/
def selfPrefixSet : Set ℕ :=
  {m | 1 ≤ m ∧ ∃ k : ℕ, m * 10 ^ k ≤ 2 ^ m ∧ 2 ^ m < (m + 1) * 10 ^ k}

/-- **Infinitude.** There are infinitely many `m` such that $2^m$ begins with `m` in decimal. -/
@[category research open, question, AMS 11]
theorem selfPrefixSet_infinite : selfPrefixSet.Infinite := by
  sorry

/-- **Logarithmic law.** The number of $m \le X$ such that $2^m$ begins with `m` in decimal is
asymptotic to $\log_{10} X$. -/
@[category research open, question, AMS 11]
theorem selfPrefixSet_count_asymptotic :
    (fun X : ℕ => ((selfPrefixSet ∩ Set.Icc 1 X).ncard : ℝ)) ~[atTop]
      fun X : ℕ => Real.logb 10 X := by
  sorry

end Arxiv.«2607.23662»
