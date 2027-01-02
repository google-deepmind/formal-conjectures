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

[Bo98] Bollobás, B., *To prove and conjecture: Paul Erdős and his mathematics*.
Amer. Math. Monthly (1998), 209–237.

[Va99] Various, *Some of Paul’s favorite problems*. Conference booklet (1999), Problem 3.61.

[Gr97] Grable, D. A., _On random greedy triangle packing_, Electronic Journal of
Combinatorics 4 (1997), Research Paper 11.

[BFL15] Bohman, T., Frieze, A., and Lubetzky, E., _Random triangle removal_,
Advances in Mathematics 280 (2015), 379--438.

[OAI26] OpenAI, [The sharp terminal leave in random triangle removal](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/188.md) (2026).

[Ke26] P. Keevash, *The terminal leave in random greedy hypergraph matching*,
[arXiv:2610.20414](https://arxiv.org/abs/2610.20414) (2026).

[An26] X. An, [Bounds from the sharp terminal leave theorem](https://github.com/dawncx0825/JSP000960-triangle-removal/blob/1dc368365fa431367bf3eb484451c5f60e5d134e/lean/JSP960/Quantitative.lean) (2026).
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

/-- Averaging a constant payoff preserves that constant. -/
@[category API, AMS 60]
theorem triangleRemovalAverage_const {n : ℕ} (c : ℝ) (fuel : ℕ)
    (G : SimpleGraph (Fin n)) : triangleRemovalAverage (fun _ ↦ c) fuel G = c := by
  classical
  induction fuel generalizing G with
  | zero => rfl
  | succ fuel ih =>
    simp only [triangleRemovalAverage]
    split_ifs with h
    · simp [ih, ne_of_gt (Nat.cast_pos.mpr h.card_pos : (0 : ℝ) < (G.cliqueFinset 3).card)]
    · rfl

open scoped Classical in
/-- A triangle-free graph is already terminal, so further steps do not change its payoff. -/
@[category API, AMS 5 60]
theorem triangleRemovalAverage_of_cliqueFree {n : ℕ} (payoff : ℕ → ℝ) (fuel : ℕ)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    triangleRemovalAverage payoff fuel G = payoff G.edgeFinset.card := by
  classical
  cases fuel <;> simp [triangleRemovalAverage, hG.cliqueFinset]

/-- Increasing a terminal payoff increases its average. -/
@[category API, AMS 60]
theorem triangleRemovalAverage_mono {n : ℕ} {p q : ℕ → ℝ} (hpq : ∀ k, p k ≤ q k)
    (fuel : ℕ) (G : SimpleGraph (Fin n)) :
    triangleRemovalAverage p fuel G ≤ triangleRemovalAverage q fuel G := by
  classical
  induction fuel generalizing G with
  | zero => exact hpq _
  | succ fuel ih =>
    simp only [triangleRemovalAverage]
    split_ifs
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦ ih _)
        (Nat.cast_nonneg _)
    · exact hpq _

/-- The probability of a terminal edge-count event. The initial edge count bounds the
number of removal steps, so this fuel runs the process until it is triangle-free. -/
noncomputable def triangleRemovalEdgeProb (n : ℕ) (P : ℕ → Prop) : ℝ :=
  open scoped Classical in
  triangleRemovalAverage (n := n) (fun k ↦ if P k then 1 else 0) (n.choose 2) ⊤

/-- The expected number of edges remaining after triangle removal from $K_n$. -/
noncomputable def triangleRemovalExpectedEdges (n : ℕ) : ℝ :=
  triangleRemovalAverage (n := n) (fun k ↦ k) (n.choose 2) ⊤

/-- Every terminal event has probability between zero and one. -/
@[category API, AMS 60]
theorem triangleRemovalEdgeProb_mem_Icc (n : ℕ) (P : ℕ → Prop) :
    triangleRemovalEdgeProb n P ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  constructor
  · simpa [triangleRemovalEdgeProb, triangleRemovalAverage_const] using
      triangleRemovalAverage_mono (fun k ↦ by split_ifs <;> norm_num :
        ∀ k, (0 : ℝ) ≤ if P k then 1 else 0) (n.choose 2) (⊤ : SimpleGraph (Fin n))
  · simpa [triangleRemovalEdgeProb, triangleRemovalAverage_const] using
      triangleRemovalAverage_mono (fun k ↦ by split_ifs <;> norm_num :
        ∀ k, (if P k then (1 : ℝ) else 0) ≤ 1) (n.choose 2) (⊤ : SimpleGraph (Fin n))

/-- The full terminal sample space has probability one. -/
@[category API, AMS 60]
theorem triangleRemovalEdgeProb_true (n : ℕ) :
    triangleRemovalEdgeProb n (fun _ ↦ True) = 1 := by
  classical
  simp [triangleRemovalEdgeProb, triangleRemovalAverage_const]

/--
Erdős Problem #1155, Part 1 [Bo98, p.231]:

$\mathbb{E}[f(n)] \asymp n^{3/2}$, i.e., there exist constants $c_1, c_2 > 0$ such that for all
sufficiently large $n$, $c_1 \cdot n^{3/2} \leq \mathbb{E}[f(n)] \leq c_2 \cdot n^{3/2}$.

Yes. OpenAI [OAI26] and Keevash [Ke26] proved that $f(n)/n^{3/2}$ converges in $L^2$ to
$1/(2\sqrt{2})$. Its expectation therefore tends to the same positive constant. See also
`expected_order` in [An26].
-/
@[category research solved, question, AMS 5 60]
theorem erdos_1155.parts.i :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, n ≥ N₀ →
        c₁ * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ triangleRemovalExpectedEdges n ∧
        triangleRemovalExpectedEdges n ≤ c₂ * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  sorry

/--
Erdős Problem #1155, Part 2 [Bo98, p.231]:

$f(n) \ll n^{3/2}$ almost surely, i.e., there exists $C > 0$ such that with
probability tending to $1$, $f(n) \leq C \cdot n^{3/2}$.

Yes. The $L^2$ limit of OpenAI [OAI26] and Keevash [Ke26] implies convergence in probability,
so any $C > 1/(2\sqrt{2})$ works. See also `terminal_tail` in [An26].
-/
@[category research solved, question, AMS 5 60]
theorem erdos_1155.parts.ii :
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
