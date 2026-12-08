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
# Lovász–Plummer Conjecture 8.1.8 (Generalized Lovász–Plummer Conjecture)

*References:*
* [LP86] Lovász, L. and Plummer, M. D. (1986). *Matching Theory.* North-Holland Mathematics
  Studies, vol. 121 (Annals of Discrete Mathematics, vol. 29), North-Holland, Amsterdam,
  Conjecture 8.1.8.
* [EKKKN11] Esperet, L., Kardoš, F., King, A. D., Král', D. and Norine, S. (2011).
  "Exponentially many perfect matchings in cubic graphs." *Adv. Math.* 227(4), pp. 1646--1664.
  [arXiv:1012.2878](https://arxiv.org/abs/1012.2878)
* [Se79] Seymour, P. D. (1979). "On multi-colourings of cubic graphs, and conjectures of
  Fulkerson and Tutte." *Proc. London Math. Soc.* (3) 38(3), pp. 423--460.
* [ELP82] Edmonds, J., Lovász, L. and Pulleyblank, W. R. (1982). "Brick decompositions and the
  matching rank of graphs." *Combinatorica* 2(3), pp. 247--274.
* [Lo87] Lovász, L. (1987). "Matching structure and the matching lattice." *J. Combin. Theory
  Ser. B* 43(2), pp. 187--222.
* [Sc98] Schrijver, A. (1998). "Counting $1$-factors in regular bipartite graphs." *J. Combin.
  Theory Ser. B* 72(1), pp. 122--135.
* [ACDD25] Abdi, A., Cornuéjols, G., Dadush, D. and Dalirrooyfard, M. (2025). "Lower bounds for
  cube-ideal set-systems." [arXiv:2505.14497](https://arxiv.org/abs/2505.14497)
-/

@[expose] public section

open SimpleGraph

namespace LovaszPlummerMatchingTheory

variable {V : Type*}

/-- The number of perfect matchings of `G`. -/
noncomputable def perfectMatchingCount (G : SimpleGraph V) : ℕ :=
  {M : G.Subgraph | M.IsPerfectMatching}.ncard

/-- A graph `G` is **matching-covered** if it is connected, has at least one perfect matching,
and every edge of `G` belongs to some perfect matching of `G`. Requiring the existence of a
perfect matching excludes the degenerate single-vertex graph. -/
def IsMatchingCovered (G : SimpleGraph V) : Prop :=
  G.Connected ∧ (∃ M : G.Subgraph, M.IsPerfectMatching) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v

/-- The edge cut $\delta_G(S)$ of a vertex set `S`: the set of edges of `G` with one endpoint
in `S` and the other outside `S`. -/
def edgeCut (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)}

/-- A finite simple graph `G` is an **`r`-graph** [Se79] if it is nonempty, `r`-regular, and every
odd vertex subset $S \subseteq V(G)$ satisfies $|\delta_G(S)| \ge r$. Note that for $r \ge 1$,
applying the odd-cut condition to $S = V(G)$ forces $|V(G)|$ to be even. -/
def IsRGraph [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (r : ℕ) : Prop :=
  Nonempty V ∧ G.IsRegularOfDegree r ∧
    ∀ S : Finset V, Odd S.card → r ≤ (edgeCut G (S : Set V)).ncard

/-- A graph `G` is **bicritical** if deleting any two distinct vertices leaves a graph with a
perfect matching. -/
def IsBicritical (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y →
    ∃ M : (G.induce ({x, y}ᶜ : Set V)).Subgraph, M.IsPerfectMatching

/-- A finite graph `G` is a **brick** [ELP82, Lo87] if it is $3$-connected and bicritical. -/
def IsBrick [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsKConnected 3 ∧ IsBicritical G

/--
**Lovász–Plummer Conjecture 8.1.8 [LP86].**

For every integer $r \ge 3$, there exist constants $c_1(r) > 1$ and $c_2(r) > 0$ such that every
finite simple $r$-regular matching-covered graph $G$ on $n$ vertices has at least
$c_2(r)\, c_1(r)^n$ perfect matchings, and furthermore $c_1(r) \to \infty$ as $r \to \infty$.
-/
@[category research open, AMS 5]
theorem lovasz_plummer_conjecture_8_1_8 :
    ∃ (c₁ c₂ : ℕ → ℝ),
      Filter.Tendsto c₁ Filter.atTop Filter.atTop ∧
      ∀ r ≥ 3, 1 < c₁ r ∧ 0 < c₂ r ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.IsRegularOfDegree r → IsMatchingCovered G →
          c₂ r * c₁ r ^ Fintype.card V ≤ (perfectMatchingCount G : ℝ) := by
  sorry

/--
**$(r - 2)$-edge-connected variant of Lovász–Plummer Conjecture 8.1.8 for $r \ge 4$.**

For a fixed integer $r \ge 4$, there exist constants $c_1 > 1$ and $c_2 > 0$ such that every
finite simple $r$-regular, $(r - 2)$-edge-connected, matching-covered graph $G$ on $n$ vertices
has at least $c_2\, c_1^n$ perfect matchings. Note that $(r - 2)$-edge-connectivity is the sharp
edge-connectivity threshold below $r$-graphs, since every $(r - 1)$-edge-connected $r$-regular
graph is automatically an $r$-graph by odd-cut parity.
-/
@[category research open, AMS 5]
theorem lovasz_plummer_conjecture_8_1_8.variants.edge_connected (r : ℕ) (hr : 4 ≤ r) :
    ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ 0 < c₂ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree r → IsMatchingCovered G → G.IsEdgeConnected (r - 2) →
        c₂ * c₁ ^ Fintype.card V ≤ (perfectMatchingCount G : ℝ) := by
  sorry

/--
**Brick variant of Lovász–Plummer Conjecture 8.1.8 for $r \ge 5$.**

For a fixed integer $r \ge 5$, there exist constants $c_1 > 1$ and $c_2 > 0$ such that every
finite simple $r$-regular brick ($3$-connected bicritical graph) $G$ on $n$ vertices has at
least $c_2\, c_1^n$ perfect matchings.
-/
@[category research open, AMS 5]
theorem lovasz_plummer_conjecture_8_1_8.variants.brick (r : ℕ) (hr : 5 ≤ r) :
    ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ 0 < c₂ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree r → IsBrick G →
        c₂ * c₁ ^ Fintype.card V ≤ (perfectMatchingCount G : ℝ) := by
  sorry

/--
**Sharp brick threshold for $r \in \{3, 4\}$.**

Every finite simple $r$-regular brick with $r \in \{3, 4\}$ is automatically an $r$-graph:
$3$-connectivity forces $|\delta_G(S)| \ge 3$ for every nontrivial odd cut $S$, and for $r = 4$
handshaking forces $|\delta_G(S)|$ to be even, hence $|\delta_G(S)| \ge 4$.
-/
@[category textbook, AMS 5]
theorem lovasz_plummer_conjecture_8_1_8.variants.brick_threshold
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : r = 3 ∨ r = 4) (hreg : G.IsRegularOfDegree r) (hbrick : IsBrick G) :
    IsRGraph G r := by
  sorry

/--
**$r$-graph growth conjecture (Part 2 of Lovász–Plummer Conjecture 8.1.8).**

There exist functions $c_1, c_2 : \mathbb{N} \to \mathbb{R}$ with $c_1(r) > 1$ and $c_2(r) > 0$
for all $r \ge 3$ and $c_1(r) \to \infty$ as $r \to \infty$, such that every finite simple
$r$-graph $G$ on $n$ vertices has at least $c_2(r)\, c_1(r)^n$ perfect matchings.
Fixed-$r$ exponential bounds ($c_1(r) > 1$, with $c_1(r) \to 1^+$) were proved for all
$r$-graphs by Abdi, Cornuéjols, Dadush, and Dalirrooyfard [ACDD25].
-/
@[category research open, AMS 5]
theorem lovasz_plummer_conjecture_8_1_8.variants.r_graph :
    ∃ (c₁ c₂ : ℕ → ℝ),
      Filter.Tendsto c₁ Filter.atTop Filter.atTop ∧
      ∀ r ≥ 3, 1 < c₁ r ∧ 0 < c₂ r ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          IsRGraph G r →
          c₂ r * c₁ r ^ Fintype.card V ≤ (perfectMatchingCount G : ℝ) := by
  sorry

/--
**The cubic case ($r = 3$), proved by Esperet, Kardoš, King, Král', and Norine [EKKKN11].**

Every finite simple $3$-regular matching-covered graph $G$ on $n$ vertices has at least
$2^{n / 3656}$ perfect matchings.
-/
@[category research solved, AMS 5]
theorem lovasz_plummer_conjecture_8_1_8.variants.cubic
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hmc : IsMatchingCovered G) :
    (2 : ℝ) ^ ((Fintype.card V : ℝ) / 3656) ≤ (perfectMatchingCount G : ℝ) := by
  sorry

end LovaszPlummerMatchingTheory
