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
# Missing fifth powers among sums of squares, cubes and fourth powers

*References:*
- [A402420](https://oeis.org/A402420)
-/

@[expose] public section

namespace OeisA402420

/-- Positive exceptions. Both $y$ and $z$ are at most $w^2$ since their powers
are bounded by $w^5$. The only possible $x$ is the integer square root of the
remainder. We check the full equality again, including when subtraction truncates. -/
def A (w : ℕ) : Prop :=
  0 < w ∧ ¬ ∃ y ∈ Finset.Icc 1 (w ^ 2), ∃ z ∈ Finset.Icc 1 (w ^ 2),
    let x := Nat.sqrt (w ^ 5 - y ^ 3 - z ^ 4)
    0 < x ∧ x ^ 2 + y ^ 3 + z ^ 4 = w ^ 5 ∧ [x, y, z, w].Nodup

@[category test, AMS 11]
theorem a_1 : A 1 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_2 : A 2 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_3 : A 3 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_4 : A 4 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_5 : A 5 := by unfold A; decide +kernel

/--
"Conjecture: 483 is the largest integer w such that the Diophantine equation
x^2 + y^3 + z^4 = w^5 with x,y,z,w pairwise distinct has no positive integer solutions."
-/
@[category research open, AMS 11]
theorem largest_exception : IsGreatest {w | A w} 483 := by
  sorry

end OeisA402420
