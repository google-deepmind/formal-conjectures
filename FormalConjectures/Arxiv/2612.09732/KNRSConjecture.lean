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
# The Kohayakawa–Nagle–Rödl–Schacht conjecture

A graph $G$ is $(\varepsilon, p)$-locally dense if $|E(G[U])| \ge (p / 2) |U|^2$ for every vertex
set $U$ with $|U| \ge \varepsilon |V(G)|$. The Kohayakawa–Nagle–Rödl–Schacht (KNRS) conjecture says
that for every graph $H$ and all $p, \eta \in (0, 1)$ there is $\varepsilon \in (0, 1]$ such that
the homomorphism density of $H$ in every $(\varepsilon, p)$-locally dense graph is at least
$(1 - \eta) p^{e(H)}$. A graph $H$ is *KNRS* if this holds for $H$.

Cliques are KNRS by induction on the order, and Reiher proved that odd cycles are KNRS. Li proves
that every graph whose blocks are cliques or cycles is KNRS.

*Reference:* [arxiv/2612.09732](https://arxiv.org/abs/2612.09732)
**Some advances on the Kohayakawa-Nagle-Rödl-Schacht conjecture**
by *Ruonan Li*
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2612.09732»

/-- A graph `G` on `n` vertices is $(\varepsilon, p)$-locally dense if every vertex set `U` with
$|U| \ge \varepsilon n$ spans at least $(p / 2) |U|^2$ edges. -/
def IsLocallyDense {n : ℕ} (ε p : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ U : Finset (Fin n), ε * n ≤ U.card →
    p / 2 * (U.card : ℝ) ^ 2 ≤ (G.induce (U : Set (Fin n))).edgeSet.ncard

open scoped Classical in
/-- A finite graph `H` is KNRS if for all $p, \eta \in (0, 1)$ there is $\varepsilon \in (0, 1]$
such that $t(H, G) \ge (1 - \eta) p^{e(H)}$ for every nonempty $(\varepsilon, p)$-locally dense
graph `G`. -/
def IsKNRS {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∀ p η : ℝ, 0 < p → p < 1 → 0 < η → η < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n), IsLocallyDense ε p G →
      (1 - η) * p ^ H.edgeSet.ncard ≤ homDensity H G

/-- Li and Xu disprove the KNRS conjecture in
[Theorem A](https://hexagonmath.org/pdf/2612.01621v1). Their counterexample replaces
the three pairs of opposite edges of $K_4$ by paths of lengths $3$, $4$ and $5$. -/
@[category research solved, AMS 5]
theorem knrs_conjecture : ¬ ∀ {V : Type} [Fintype V] (H : SimpleGraph V), IsKNRS H := by
  sorry

end Arxiv.«2612.09732»
