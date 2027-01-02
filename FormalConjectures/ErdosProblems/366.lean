/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 366

*References:*
- [erdosproblems.com/366](https://www.erdosproblems.com/366)
- [An26] X. An, [A weighted three-frequency bound for a cube-full successor of a powerful integer](https://github.com/dawncx0825/JSP000302-Erdos366/blob/8f76fe9ea60687d07f1788cf11fd544d833c522a/paper/Erdos-366.pdf) (2026).
- [OAI26] OpenAI, [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) (2026).
-/

@[expose] public section

namespace Erdos366

/--
Are there any $2$-full $n$ such that $n+1$ is $3$-full?

The answer is no [An26, Theorem 1]. The argument uses the spectral height inequality
[OAI26, Theorem 3.3] to bound $n+1$ and a finite computation to exclude the remaining cases.
-/
@[category research solved, question, AMS 11]
theorem erdos_366 : ¬ ∃ n > 0, (2).Full n ∧ (3).Full (n + 1) := by
  sorry

/--
Note that $8$ is $3$-full and $9$ is 2-full.
-/
@[category test, AMS 11]
theorem exists_three_full_then_two_full : ∃ n > 0, (3).Full n ∧ (2).Full (n + 1) := by
  use 8
  norm_num +contextual [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]

/--
Erdős and Graham asked whether $(8, 9)$ is the only pair of consecutive integers $n$, $n+1$
with $n$ $3$-full and $n+1$ $2$-full. The answer is no: $12167 = 23^3$ and
$12168 = 2^3 3^2 13^2$ is another such pair, already known to Golomb [Go70].
-/
@[category research solved, question, AMS 11]
theorem erdos_366.variants.three_two :
    ¬ ∀ n > 0, (3).Full n ∧ (2).Full (n + 1) → n = 8 := by
  refine fun h ↦ absurd (h 12167 (by norm_num) ?_) (by norm_num)
  norm_num +contextual [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]

/--
Are there any consecutive pairs of $3$-full integers?

No. Every $3$-full number is $2$-full, so this follows from [An26, Theorem 1].
-/
@[category research solved, question, AMS 11]
theorem erdos_366.variants.weaker :
    ¬ ∃ n > 0, (3).Full n ∧ (3).Full (n + 1) := by
  sorry


end Erdos366
