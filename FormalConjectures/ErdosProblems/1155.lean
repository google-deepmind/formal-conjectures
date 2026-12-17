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
# Erdős Problem 1155

*Reference:* [erdosproblems.com/1155](https://www.erdosproblems.com/1155)

Construct a random graph on $n$ vertices in the following way: begin with the complete graph
$K_n$. At each stage, choose uniformly a random triangle in the graph and delete all the edges
of this triangle. Repeat until the graph is triangle-free. If $f(n)$ is the number of edges
remaining, is it true that $\mathbb{E}[f(n)] \asymp n^{3/2}$ and that $f(n) \ll n^{3/2}$
almost surely?

A problem of Bollobás and Erdős [Bo98, p.231][Va99, 3.61].

Bohman, Frieze, and Lubetzky [BFL15] proved that $f(n) = n^{3/2 + o(1)}$ a.s.

[Bo98] Bollobás, B., _Modern Graph Theory_, Graduate Texts in Mathematics 184, Springer (1998).

[Va99] Vu, V. H. (1999), 3.61.

[Gr97] Grable, D. A., _On random greedy triangle packing_, Electronic Journal of
Combinatorics 4 (1997), Research Paper 11.

[BFL15] Bohman, T., Frieze, A., and Lubetzky, E., _Random triangle removal_,
Advances in Mathematics 280 (2015), 379--438.
-/

@[expose] public section

open SimpleGraph Filter

open scoped Topology

namespace Erdos1155

open scoped Classical in
/-- Expected terminal payoff for uniform triangle removal from `G`, with at most `fuel`
steps. At each step all three edges of a uniformly chosen triangle are removed. -/
noncomputable def triangleRemovalAverage {n : ℕ} (payoff : ℕ → ℝ) :
    ℕ → SimpleGraph (Fin n) → ℝ
  | 0, G => payoff G.edgeFinset.card
  | fuel + 1, G =>
    let triangles := G.cliqueFinset 3
    if triangles.Nonempty then
      (∑ t ∈ triangles, triangleRemovalAverage payoff fuel
        (G.deleteEdges (t.offDiag.image Sym2.mk.uncurry))) / triangles.card
    else payoff G.edgeFinset.card

/-- The probability of a terminal edge-count event. The initial edge count bounds the
number of removal steps, so this fuel runs the process until it is triangle-free. -/
noncomputable def triangleRemovalEdgeProb (n : ℕ) (P : ℕ → Prop) : ℝ :=
  open scoped Classical in
  triangleRemovalAverage (n := n) (fun k ↦ if P k then 1 else 0) (n.choose 2) ⊤

/-- The expected number of edges remaining after triangle removal from $K_n$. -/
noncomputable def triangleRemovalExpectedEdges (n : ℕ) : ℝ :=
  triangleRemovalAverage (n := n) (fun k ↦ k) (n.choose 2) ⊤

/--
Erdős Problem #1155, Part 1 [Bo98, p.231]:

$\mathbb{E}[f(n)] \asymp n^{3/2}$, i.e., there exist constants $c_1, c_2 > 0$ such that for all
sufficiently large $n$, $c_1 \cdot n^{3/2} \leq \mathbb{E}[f(n)] \leq c_2 \cdot n^{3/2}$.
-/
@[category research open, question, AMS 5 60]
theorem erdos_1155 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, n ≥ N₀ →
        c₁ * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ triangleRemovalExpectedEdges n ∧
        triangleRemovalExpectedEdges n ≤ c₂ * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  sorry

/--
Erdős Problem #1155, Part 2 [Bo98, p.231]:

$f(n) \ll n^{3/2}$ almost surely, i.e., there exists $C > 0$ such that with
probability tending to $1$, $f(n) \leq C \cdot n^{3/2}$.
-/
@[category research open, question, AMS 5 60]
theorem erdos_1155.variants.almost_sure :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ =>
        triangleRemovalEdgeProb n (fun k => (k : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2)))
        atTop (nhds 1) := by
  sorry

/--
Erdős Problem #1155, Variant (Bohman–Frieze–Lubetzky [BFL15]):

$f(n) = n^{3/2 + o(1)}$ almost surely, i.e., for every $\varepsilon > 0$, the probability that
$n^{3/2 - \varepsilon} \leq f(n) \leq n^{3/2 + \varepsilon}$ tends to $1$ as $n \to \infty$.
This gives the exponent $3/2$ but does not establish the constant-factor upper bound in Part 2.
-/
@[category research solved, AMS 5 60]
theorem erdos_1155.variants.bfl15 :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        triangleRemovalEdgeProb n (fun k =>
          (n : ℝ) ^ ((3 : ℝ) / 2 - ε) ≤ (k : ℝ) ∧
          (k : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 + ε)))
        atTop (nhds 1) := by
  sorry

end Erdos1155
