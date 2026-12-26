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
# Minimum and maximum bisections of random regular graphs

Problem 32 of Randomstrasse 101: the Zdeborová–Boettcher conjecture on the symmetry between
minimum and maximum bisections of random regular graphs.

*References:*
- [Randomstrasse 101, Problems 32–33](https://randomstrasse101.math.ethz.ch/posts/GraphBisections/).
- [L. Zdeborová and S. Boettcher, *A conjecture on the maximum cut and bisection width in
  random regular graphs*](https://doi.org/10.1088/1742-5468/2010/02/P02020).
-/

@[expose] public section

noncomputable section

namespace RandomRegularBisections

open Filter Topology

/-- The number of edges between $S$ and its complement. -/
def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ := by
  classical
  exact (G.interedges S Sᶜ).card

/-- The minimum cut size over all sets containing exactly half of the vertices. -/
def minBisection {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {c | ∃ S : Finset (Fin n), 2 * S.card = n ∧ cutSize G S = c}

/-- The maximum cut size over all sets containing exactly half of the vertices. -/
def maxBisection {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {c | ∃ S : Finset (Fin n), 2 * S.card = n ∧ cutSize G S = c}

/-- The expectation of $f$ for a uniformly random simple $d$-regular graph on $n$ labelled
vertices. -/
def regularExpectation (n d : ℕ) (f : SimpleGraph (Fin n) → ℝ) : ℝ := by
  classical
  let graphs := Finset.univ.filter fun G : SimpleGraph (Fin n) => G.IsRegularOfDegree d
  exact (∑ G ∈ graphs, f G) / (graphs.card : ℝ)

/--
**Randomstrasse 101, Conjecture 32.** For every fixed $d \ge 3$, a uniformly random simple
$d$-regular graph $G_d$ on an even number $n$ of vertices satisfies
$$\frac1n \mathbb{E}\,\mathrm{MinBis}(G_d) + \frac1n \mathbb{E}\,\mathrm{MaxBis}(G_d)
= \frac d2 + o(1)$$
as $n \to \infty$.
-/
@[category research open, AMS 5 60]
theorem min_max_bisections :
    ∀ d : ℕ, 3 ≤ d →
      Tendsto (fun k : ℕ =>
        regularExpectation (2 * k) d (fun G => (minBisection G : ℝ) + (maxBisection G : ℝ)) /
          (2 * k : ℕ)) atTop (𝓝 ((d : ℝ) / 2)) := by
  sorry

end RandomRegularBisections
