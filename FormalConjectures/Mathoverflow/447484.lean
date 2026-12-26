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
# Mathoverflow 447484: Transcendence of sums of reciprocals of partition numbers

Let $p(n)$ be the number of partitions of $n$ and let $q(n)$ be the number of partitions of $n$
into distinct parts. Zhi-Wei Sun conjectured that both
$$\sum_{n=1}^{\infty}\frac{1}{p(n)}\qquad\text{and}\qquad\sum_{n=1}^{\infty}\frac{1}{q(n)}$$
are transcendental, and also asked whether either can be proved irrational.

*References:*
- [mathoverflow/447484](https://mathoverflow.net/questions/447484).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A078506](https://oeis.org/A078506).
- [OEIS A237515](https://oeis.org/A237515).
-/

@[expose] public section

namespace Mathoverflow447484

/-- The sum $\sum_{n=1}^{\infty} 1/p(n)$, where $p(n)$ is the number of partitions of $n$. -/
noncomputable def s : ℝ := ∑' n : ℕ, 1 / (Nat.partitionNumber (n + 1) : ℝ)

/-- The sum $\sum_{n=1}^{\infty} 1/q(n)$, where $q(n)$ is the number of partitions of $n$
into distinct parts. -/
noncomputable def t : ℝ := ∑' n : ℕ, 1 / ((Nat.Partition.distincts (n + 1)).card : ℝ)

/-- Are both $\sum_{n=1}^{\infty} 1/p(n)$ and $\sum_{n=1}^{\infty} 1/q(n)$ transcendental? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_447484 : Transcendental ℚ s ∧ Transcendental ℚ t := by
  sorry

/-- Is $\sum_{n=1}^{\infty} 1/p(n)$ irrational? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_447484.variants.irrational_partitions : Irrational s := by
  sorry

/-- Is $\sum_{n=1}^{\infty} 1/q(n)$ irrational? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_447484.variants.irrational_strict_partitions : Irrational t := by
  sorry

end Mathoverflow447484
