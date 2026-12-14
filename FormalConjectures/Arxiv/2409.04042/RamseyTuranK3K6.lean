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
# A step towards the Ramsey–Turán conjecture for $K_3$ and $K_6$

A graph `G` is $(K_p, K_q)$-free if its edges can be coloured red and blue so that there is no red
$K_p$ and no blue $K_q$. Let $\mathrm{RT}(n, p, q, \delta n)$ be the maximum number of edges of an
`n`-vertex $(K_p, K_q)$-free graph with independence number at most $\delta n$, and let
$\rho(p, q, \delta)$ be the limit of $\mathrm{RT}(n, p, q, \delta n) / n^2$. Kim, Kim and Liu (2019)
showed $\rho(3, 6, \delta) \ge 5/12 + \delta/2 + 2 \delta^2$ by an explicit construction and
conjectured equality for all sufficiently small $\delta > 0$. Hu and Lin prove the upper bound
$\rho(3, 6, \delta) \le 5/12 + \delta/2 + 2.1025 \delta^2$.

*Reference:* [arxiv/2409.04042](https://arxiv.org/abs/2409.04042)
**A step towards the Ramsey-Turán conjecture for $K_3$ and $K_6$**
by *Xinyu Hu, Qizhong Lin*
-/

@[expose] public section

open Filter SimpleGraph

namespace Arxiv.«2409.04042»

open scoped Classical in
/-- Conjecture of Kim, Kim and Liu: there is $\delta_0 > 0$ such that for every
$0 < \delta < \delta_0$ the Ramsey–Turán density satisfies
$\rho(3, 6, \delta) \le 5/12 + \delta/2 + 2 \delta^2$. That is, for every $\varepsilon > 0$ and all
large `n`, every `n`-vertex graph with independence number at most $\delta n$ whose edges can be
coloured with no red $K_3$ and no blue $K_6$ has at most
$(5/12 + \delta/2 + 2 \delta^2 + \varepsilon) n^2$ edges. The matching lower bound is the
construction of Kim, Kim and Liu. -/
@[category research open, AMS 5]
theorem ramsey_turan_k3_k6_upper_bound :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n),
        (∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧ (G \ R).CliqueFree 6) →
        (G.indepNum : ℝ) ≤ δ * n →
        (G.edgeFinset.card : ℝ) ≤ (5 / 12 + δ / 2 + 2 * δ ^ 2 + ε) * n ^ 2 := by
  sorry

end Arxiv.«2409.04042»
