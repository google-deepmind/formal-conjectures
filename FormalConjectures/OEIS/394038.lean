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
# Representations by a quadratic expression with ordered variables

For $n\ge 0$, the term $a(n)$ counts triples of integers $0<x<y<z$
with $2x^2+yz=n$.

*References:*
- [A394038](https://oeis.org/A394038)
-/

@[expose] public section

namespace OeisA394038

/-- Count pairs $(x,y)$ for which $z=(n-2x^2)/y$ is an integer greater than $y$.
The bounds $x,y\le n$ follow from the equation. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun (x, y) ↦
    x < y ∧ 2 * x ^ 2 + y ^ 2 < n ∧ y ∣ n - 2 * x ^ 2).card

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 1 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 1 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 1 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 0 := by unfold a; decide +kernel

@[category test, AMS 11]
theorem a_14 : a 14 = 2 := by unfold a; decide +kernel

/--
Robert Israel's positivity conjecture for A394038:
"Conjecture: $a(n) > 0$ for all $n > 861$."
-/
@[category research open, AMS 11]
theorem positive_after_861 : ∀ n > 861, 0 < a n := by
  sorry

end OeisA394038
