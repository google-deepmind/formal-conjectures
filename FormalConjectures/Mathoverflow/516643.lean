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
# A directional inequality for four unit vectors

*References:*
- [Paradox, MathOverflow 516643](https://mathoverflow.net/questions/516643)
-/

@[expose] public section

namespace Mathoverflow516643

/--
Let $x_1,\ldots,x_4$ be unit vectors in $\mathbb R^k$ whose convex hull contains
the origin. Put $v=\sum_i x_i$ and assume $sv\ne 2x_i$ for all $i$ and $0\le s\le 1$.
Does the following equivalent form of the directional cocoercivity inequality hold
for every $0\le t\le 1$?
$$\left\|\sum_i\frac{2x_i-tv}{\|2x_i-tv\|}-(1-t)v\right\|\le t\|v\|.$$
-/
@[category research open, question, AMS 26 52]
theorem directional_bound :
    ∀ (k : ℕ) (x : Fin 4 → EuclideanSpace ℝ (Fin k))
    (hx : ∀ i, ‖x i‖ = 1) (ho : 0 ∈ convexHull ℝ (Set.range x)),
    let v := ∑ i, x i
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, s • v ≠ (2 : ℝ) • x i) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(∑ i, ‖(2 : ℝ) • x i - t • v‖⁻¹ • ((2 : ℝ) • x i - t • v)) -
        (1 - t) • v‖ ≤ t * ‖v‖ := by
  sorry

end Mathoverflow516643
