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
# The Bollobás–Meir TSP conjecture

For a finite set $X \subseteq [0, 1]^k$, a tour of `X` visits every point once and returns to the
start. Bollobás and Meir showed that some tour has $\sum |x_i - x_{i+1}|^k$ bounded by a constant
$c_k$ that depends only on `k`. They conjectured $c_k = 2 \cdot k^{k / 2}$. This is false for
$k = 3$, where the lower bound is $2^{7 / 2}$. The adjusted conjecture is open for every $k > 2$.
The paper proves it up to a factor $1 + o(1)$.

*Reference:* [arxiv/2603.22010](https://arxiv.org/abs/2603.22010)
**Bollobás–Meir TSP Conjecture Holds Asymptotically**
by *Alexey Gordeev*
-/

@[expose] public section

namespace Arxiv.«2603.22010»

/-- The sum of the `k`-th powers of the Euclidean lengths of the edges of the closed tour
$x(0), x(1), \dots, x(n - 1)$, which returns from the last point to the first. -/
noncomputable def tourSum (k : ℕ) {n : ℕ} (x : Fin n → Fin k → ℝ) : ℝ :=
  ∑ i : Fin n, (√(∑ j, (x i j - x (finRotate n i) j) ^ 2)) ^ k

/-- The adjusted Bollobás–Meir conjecture for $k \ge 4$: every finite set in the unit cube
$[0, 1]^k$ has a tour with $\sum |x_i - x_{i+1}|^k \le 2 \cdot k^{k / 2}$. -/
@[category research open, AMS 5 52]
theorem bollobas_meir (k : ℕ) (hk : 4 ≤ k) (X : Finset (Fin k → ℝ))
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : Fin X.card ≃ X, tourSum k (fun i => (σ i).1) ≤ 2 * (k : ℝ) ^ ((k : ℝ) / 2) := by
  sorry

/-- The adjusted Bollobás–Meir conjecture for $k = 3$: the constant is $2^{7 / 2}$ and not
$2 \cdot 3^{3 / 2}$. -/
@[category research open, AMS 5 52]
theorem bollobas_meir_three (X : Finset (Fin 3 → ℝ))
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : Fin X.card ≃ X, tourSum 3 (fun i => (σ i).1) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) := by
  sorry

end Arxiv.«2603.22010»
