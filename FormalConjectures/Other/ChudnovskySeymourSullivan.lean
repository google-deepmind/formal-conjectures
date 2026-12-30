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
# The Chudnovsky–Seymour–Sullivan conjecture

For a digraph $G$, let $\beta(G)$ be the least number of arcs whose deletion leaves $G$ acyclic,
and $\gamma(G)$ the number of unordered pairs of distinct vertices joined by no arc. A digraph is
$m$-free if it has no directed cycle of length at most $m$. Chudnovsky, Seymour and Sullivan
proved $\beta(G) \le \gamma(G)$ for every $3$-free digraph and conjectured
$\beta(G) \le \gamma(G)/2$ [CSS08]. The directed $4$-cycle shows that the constant $1/2$ cannot
be lowered.

The conjecture is open [CHL26]. Known general bounds include $\beta(G) \le 0.88\,\gamma(G)$
[DHP11] and $\beta(G) \le 0.8616\,\gamma(G)$ [CKLS15]. It holds when the vertex set is the
union of two cliques and for circular interval digraphs [CSS08]. For $m$-free digraphs Sullivan
conjectured $\beta(G) \le 2\gamma(G)/((m+1)(m-2))$ [LX13, Conjecture 1.3]; Liang and Xu proved
$\beta(G) \le \gamma(G)/(m-2)$ for $m \ge 4$ [LX13], and Fox, Keevash and Sudakov proved
$\beta(G) \le c\,\gamma(G)/r^2$ when every directed cycle has length at least $r \ge 4$ [FKS10].

As in [CSS08], digraphs have no parallel arcs, which matches `Digraph V`.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/non_edges_vs_feedback_edge_sets_in_digraphs)
* [CSS08] Chudnovsky, M., Seymour, P., Sullivan, B. (2008). "Cycles in dense digraphs."
  *Combinatorica* 28, pp. 1--18.
* [FKS10] Fox, J., Keevash, P., Sudakov, B. (2010). "Directed graphs without short cycles."
  *Combin. Probab. Comput.* 19, pp. 285--301. [arXiv:0809.4690](https://arxiv.org/abs/0809.4690)
* [DHP11] Dunkum, M., Hamburger, P., Pór, A. (2011). "Destroying cycles in digraphs."
  *Combinatorica* 31, pp. 55--66.
* [LX13] Liang, H., Xu, J.-M. (2013). "Minimum feedback arc set of m-free digraphs."
  *Inform. Process. Lett.* 113, pp. 260--264. [arXiv:1204.4516](https://arxiv.org/abs/1204.4516)
* [CKLS15] Chen, K., Karson, S., Liu, D., Shen, J. (2015). "On the Chudnovsky–Seymour–Sullivan
  conjecture on cycles in triangle-free digraphs." *Electron. J. Linear Algebra* 28.
  [arXiv:0909.2468](https://arxiv.org/abs/0909.2468)
* [CHL26] Chen, B., Hou, J., Liu, S. (2026). "Feedback edge set in bipartite digraph."
  [arXiv:2609.06462](https://arxiv.org/abs/2609.06462)
-/

@[expose] public section

namespace ChudnovskySeymourSullivan

variable {V : Type*}

/-- `G` is $3$-free: it has no directed cycle of length at most $3$, that is, no loop, no digon
and no directed triangle. -/
def IsThreeFree (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, G.Adj u v → ¬ G.Adj v u) ∧
    ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj w u

/-- `G` is $m$-free: there is no closed directed walk $p_0 \to \dots \to p_n \to p_0$ of length
$n + 1 \le m$. -/
def IsFree (G : Digraph V) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin (n + 1) → V), n < m → (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) →
    ¬ G.Adj (p (Fin.last n)) (p 0)

/-- `G` has no directed cycle. -/
def IsAcyclic (G : Digraph V) : Prop := ∀ v, ¬ Relation.TransGen G.Adj v v

/-- $\gamma(G)$: the number of unordered pairs of distinct vertices joined by no arc of `G`. -/
noncomputable def nonEdgeCount (G : Digraph V) : ℕ :=
  (G.toSimpleGraphInclusiveᶜ).edgeSet.ncard

/-- `G` with the arcs in `F` deleted. -/
def deleteArcs (G : Digraph V) (F : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ F

@[category API, AMS 5]
theorem deleteArcs_adj {G : Digraph V} {F : Finset (V × V)} {u v : V} :
    (deleteArcs G F).Adj u v ↔ G.Adj u v ∧ (u, v) ∉ F := Iff.rfl

/-- Deleting every arc leaves an acyclic digraph. -/
@[category API, AMS 5]
theorem isAcyclic_deleteArcs_univ [Fintype V] (G : Digraph V) :
    IsAcyclic (deleteArcs G Finset.univ) := by
  intro v h
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp h
  exact hb.2 (Finset.mem_univ _)

/--
**The Chudnovsky–Seymour–Sullivan conjecture.** If $G$ is $3$-free, then
$\beta(G) \le \gamma(G)/2$ [CSS08].
-/
@[category research open, AMS 5]
theorem chudnovsky_seymour_sullivan :
    ∀ {V : Type} [Fintype V] (G : Digraph V), IsThreeFree G →
      ∃ F : Finset (V × V), 2 * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

/--
If $G$ is $3$-free, then $\beta(G) \le \gamma(G)$ [CSS08, 1.1].

An unconditional pure-Mathlib Lean 4 proof (verified against Lean 4.35.0, NanoDa, and `con-ron`
with `lake comparator`) is available in
`https://github.com/Magicalliuning/css-three-free-digraph-le-gamma-lean` (commit `76307b6`).
-/
@[category research solved, AMS 5]
theorem chudnovsky_seymour_sullivan.variants.le_gamma {V : Type} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

/-- If $G$ is $3$-free, then $\beta(G) \le 0.88\,\gamma(G)$ [DHP11]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000170"]
theorem chudnovsky_seymour_sullivan.variants.dunkum_hamburger_por {V : Type} [Fintype V]
    (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), (F.card : ℝ) ≤ 0.88 * nonEdgeCount G ∧
      IsAcyclic (deleteArcs G F) := by
  sorry

/-- If $G$ is $3$-free, then $\beta(G) \le 0.8616\,\gamma(G)$ [CKLS15]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000170"]
theorem chudnovsky_seymour_sullivan.variants.chen_karson_liu_shen {V : Type} [Fintype V]
    (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), (F.card : ℝ) ≤ 0.8616 * nonEdgeCount G ∧
      IsAcyclic (deleteArcs G F) := by
  sorry

/-- The conjecture holds when the vertex set is the union of two sets $M$ and $M^c$ in which every
two distinct vertices are joined by an arc [CSS08, 3.1]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000070"]
theorem chudnovsky_seymour_sullivan.variants.two_cliques {V : Type} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) (M : Set V) (hM : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → G.Adj u v ∨ G.Adj v u)
    (hMc : ∀ u ∉ M, ∀ v ∉ M, u ≠ v → G.Adj u v ∨ G.Adj v u) :
    ∃ F : Finset (V × V), 2 * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

/-- **Sullivan's conjecture.** If $G$ is $m$-free with $m \ge 3$, then
$\beta(G) \le 2\gamma(G)/((m+1)(m-2))$ [LX13, Conjecture 1.3]. Here $m = k + 3$; the case $k = 0$
is `chudnovsky_seymour_sullivan`. -/
@[category research open, AMS 5]
theorem chudnovsky_seymour_sullivan.variants.sullivan :
    ∀ {V : Type} [Fintype V] (G : Digraph V) (k : ℕ), IsFree G (k + 3) →
      ∃ F : Finset (V × V), (k + 4) * (k + 1) * F.card ≤ 2 * nonEdgeCount G ∧
        IsAcyclic (deleteArcs G F) := by
  sorry

/-- If $G$ is $m$-free with $m \ge 4$, then $\beta(G) \le \gamma(G)/(m-2)$ [LX13, Theorem 1.4].
Here $m = k + 4$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000171"]
theorem chudnovsky_seymour_sullivan.variants.liang_xu {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (hG : IsFree G (k + 4)) :
    ∃ F : Finset (V × V), (k + 2) * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

/-- There is a constant $c$ such that $\beta(G) \le c\,\gamma(G)/r^2$ whenever every directed cycle
of $G$ has length at least $r \ge 4$ [FKS10]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000038"]
theorem chudnovsky_seymour_sullivan.variants.fox_keevash_sudakov :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type} [Fintype V] (G : Digraph V) (r : ℕ), 4 ≤ r →
      IsFree G (r - 1) → ∃ F : Finset (V × V),
        (F.card : ℝ) ≤ c * nonEdgeCount G / r ^ 2 ∧ IsAcyclic (deleteArcs G F) := by
  sorry

end ChudnovskySeymourSullivan
