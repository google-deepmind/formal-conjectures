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

/-! # Mathoverflow 426277

Let $P_0, P_1, \dots, P_{n-1}$ be the vertices of an $n$-gon in $\mathbb{R}^2$. Let $s_i$ be the side
lengths $d(P_i, P_{i+1})$ where indices are taken modulo $n$. The conjecture states that
$4 \tan(\pi/n) \text{Area} \leq \sum_{i=0}^{n-1} s_i^2 - \frac{1}{n-2} \sum_{i=0}^{n-1} (s_i - s_{i+1})^2$.

*References:*
- [mathoverflow/426277](https://mathoverflow.net/questions/426277), asked by user
  [*user156447*](https://mathoverflow.net/users/156447).
-/

@[expose] public section

namespace Mathoverflow426277

open EuclideanSpace Finset

/--
Let $P$ be a polygon with $n$ vertices in $\mathbb{R}^2$. The conjecture relates the area,
side lengths, and differences between adjacent side lengths.
-/
@[category research open, AMS 51]
theorem mathoverflow_426277 {n : ℕ} [NeZero n] (h_n : 3 ≤ n) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    let s : Fin n → ℝ := fun i => dist (P i) (P (i + 1))
    let area : ℝ := (1 / 2) * |∑ i : Fin n, (P i 0 * P (i + 1) 1 - P (i + 1) 0 * P i 1)|
    4 * Real.tan (Real.pi / n) * area ≤
      (∑ i : Fin n, (s i)^2) - (1 / (n - 2)) * (∑ i : Fin n, (s i - s (i + 1))^2) := by
  sorry

end Mathoverflow426277
