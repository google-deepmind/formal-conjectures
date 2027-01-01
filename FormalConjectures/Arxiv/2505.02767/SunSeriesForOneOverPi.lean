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
# Series for $1 / \pi$ involving the polynomials $S_n^{(2)}(x)$

Zhi-Wei Sun studies the polynomials
$S_n^{(m)}(x) = \sum_{i,j=0}^n C(n,i)^m C(n,j)^m C(i+j,i) x^{i+j}$ and conjectures two series for
$1 / \pi$ with $m = 2$.

*Reference:* [arxiv/2505.02767](https://arxiv.org/abs/2505.02767)
**A family of polynomials and related congruences and series**
by *Zhi-Wei Sun*
-/

@[expose] public section

namespace Arxiv.«2505.02767»

open Finset Real

/-- The polynomial $S_n^{(m)}(x) = \sum_{i,j=0}^n C(n,i)^m C(n,j)^m C(i+j,i) x^{i+j}$. -/
noncomputable def S (m n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    (n.choose i : ℝ) ^ m * (n.choose j : ℝ) ^ m * ((i + j).choose i : ℝ) * x ^ (i + j)

/-- Sun's conjecture:
$\sum_{k \ge 0} (7k + 1) S_k^{(2)}(1/11) / 9^k = 5445 / (104 \sqrt{39} \pi)$. -/
@[category research open, AMS 11 40]
theorem sun_series_one_eleventh :
    HasSum (fun k : ℕ ↦ (7 * k + 1) * S 2 k (1 / 11) / 9 ^ k)
      (5445 / (104 * √39 * π)) := by
  sorry

/-- Sun's conjecture:
$\sum_{k \ge 0} (1365k + 181) S_k^{(2)}(1/18) / 16^k = 1377 / (\sqrt{2} \pi)$. -/
@[category research open, AMS 11 40]
theorem sun_series_one_eighteenth :
    HasSum (fun k : ℕ ↦ (1365 * k + 181) * S 2 k (1 / 18) / 16 ^ k)
      (1377 / (√2 * π)) := by
  sorry

end Arxiv.«2505.02767»
