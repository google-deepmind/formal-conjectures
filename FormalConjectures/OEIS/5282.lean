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
meta import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Mian–Chowla sequence

The Mian–Chowla sequence is the greedy Sidon sequence (`greedySidon` from
`FormalConjecturesForMathlib.Combinatorics.Basic`): $a(1) = 1$, and $a(n)$ is the smallest
integer larger than $a(n-1)$ such that the pairwise sums $a(i) + a(j)$ with $1 \le i \le j \le n$
are all distinct.

We index the sequence from $0$, so that $a(0) = 1$ is the first term; the OEIS entry lists its
terms starting at $n = 1$.  This is a different question from Erdős Problem 340
(`FormalConjectures/ErdosProblems/340.lean`), which asks about the order of growth of the
counting function.

*References:*
- [A005282](https://oeis.org/A005282)
- [Erdős Problem 340](../ErdosProblems/340.lean)
-/

@[expose] public section

open Finset

namespace OeisA5282

/-- The Mian–Chowla sequence is the greedy Sidon sequence, indexed from `0`. -/
abbrev a (n : ℕ) : ℕ := greedySidon n

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  simp [a, greedySidon, greedySidon.aux, greedySidon.go]
  norm_num [Nat.find_eq_iff, IsSidon]
  lia

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide +native

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by decide +native

@[category test, AMS 11]
theorem a_4 : a 4 = 13 := by decide +native

@[category test, AMS 11]
theorem a_5 : a 5 = 21 := by decide +native

/--
Conjecture (Thomas Ordowski, 2014): $a(n) \sim n^3 / \log(n)^2$.

- [A005282](https://oeis.org/A005282)
-/
@[category research open, AMS 11]
theorem conjecture :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((n : ℝ) + 1) ^ 3 / (Real.log ((n : ℝ) + 1)) ^ 2) := by
  sorry

end OeisA5282
