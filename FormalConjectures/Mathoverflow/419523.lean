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
# Mathoverflow 419523: Algebraic sums of reciprocals of factorials

For $A \subseteq \mathbb{N}$, let $x_A = \sum_{n \in A} 1/n!$. If $A$ is infinite, then
$x_A$ is irrational.

Is there an infinite set $A \subseteq \mathbb{N}$ for which $x_A$ is algebraic?

It is expected that the answer is no, but the known transcendence criteria that depend only
on the decay of the summands require faster growth than $n!$.

*References:*
- [mathoverflow/419523](https://mathoverflow.net/questions/419523).
-/

@[expose] public section

namespace Mathoverflow419523

/--
Is there an infinite set $A \subseteq \mathbb{N}$ such that $\sum_{n \in A} 1/n!$ is
algebraic?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_419523 :
    ∃ A : Set ℕ, A.Infinite ∧
      IsAlgebraic ℚ (∑' n : ℕ, A.indicator (fun m : ℕ ↦ (1 : ℝ) / m.factorial) n) := by
  sorry

end Mathoverflow419523
