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
# Negative association in uniform forests

Let $F$ be a forest of a finite graph $G$ (an acyclic set of edges) chosen uniformly at random.
The conjecture says that for distinct edges $e$ and $f$,
$P(e \in F \mid f \in F) \le P(e \in F)$ [Pe00], [GW04]; see also [SW08]. Equivalently, if
$N(X)$ is the number of forests containing all edges of $X$, then
$N(\{e, f\}) \, N(\emptyset) \le N(\{e\}) \, N(\{f\})$ [GW04, (1.2)].

The analogue for uniform spanning trees is a theorem going back to Kirchhoff [FM92]. For forests
the conjecture is open [Pu26]. It holds for graphs with at most $8$ vertices [GW04, Theorem 1.5],
for complete graphs with many vertices [St11] and with a factor $2$ on the right-hand side
[BH20]. Recent preprints claim the case where $e$ and $f$ share a vertex [Pu26], all complete
graphs [Gu26] and complete bipartite graphs [CF26].

The statement follows [GW04]: graphs are simple, $e \ne f$, and the inequality is in counting
form. The Open Problem Garden page omits $e \ne f$, which is needed since the empty forest gives
$P(e \in F) < 1$. The weighted version, which covers multigraphs, is [Pu26, Conjecture 1.1].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/negative_association_in_uniform_forests)
* [Pe00] Pemantle, R. (2000). "Towards a theory of negative dependence." *J. Math. Phys.* 41,
  pp. 1371--1390. [arXiv:math/0404095](https://arxiv.org/abs/math/0404095)
* [GW04] Grimmett, G. R., Winkler, S. N. (2004). "Negative association in uniform forests and
  connected graphs." *Random Structures Algorithms* 24, pp. 444--460.
  [arXiv:math/0302185](https://arxiv.org/abs/math/0302185)
* [FM92] Feder, T., Mihail, M. (1992). "Balanced matroids." *Proc. 24th ACM STOC*, pp. 26--38.
* [SW08] Semple, C., Welsh, D. (2008). "Negative correlation in graphs and matroids."
  *Combin. Probab. Comput.* 17, pp. 423--435.
* [St11] Stark, D. (2011). "The edge correlation of random forests." *Ann. Comb.* 15,
  pp. 529--539.
* [BH20] Brändén, P., Huh, J. (2020). "Lorentzian polynomials." *Ann. of Math.* 192,
  pp. 821--891. [arXiv:1902.03719](https://arxiv.org/abs/1902.03719)
* [Gu26] Gupta, A. (2026). "Edges of the uniform random forest of $K_n$ are pairwise negatively
  correlated for every $n$." [arXiv:2609.26134](https://arxiv.org/abs/2609.26134)
* [CF26] Cao, Y., Fu, H. (2026). "Negative edge correlation in complete bipartite graphs."
  [arXiv:2610.36749](https://arxiv.org/abs/2610.36749)
* [Pu26] Purbhoo, K. (2026). "Negative correlation for spanning forests."
  [arXiv:2612.21051](https://arxiv.org/abs/2612.21051)
-/

@[expose] public section

open SimpleGraph

namespace UniformForests

/-- The number of forests of `G` containing every edge of `X`. A forest is an acyclic subgraph
on all vertices of `G`; the empty forest counts. -/
noncomputable def numForests {V : Type*} (G : SimpleGraph V) (X : Set (Sym2 V)) : ℕ :=
  {F : SimpleGraph V | F ≤ G ∧ F.IsAcyclic ∧ X ⊆ F.edgeSet}.ncard

/-- Every finite graph has at least one forest, the empty one. -/
@[category API, AMS 5]
theorem numForests_empty_pos {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 < numForests G ∅ :=
  Set.ncard_pos (Set.toFinite _) |>.mpr ⟨⊥, bot_le, isAcyclic_bot, Set.empty_subset _⟩

/--
**Negative association in uniform forests.** For distinct edges $e$ and $f$ of a finite graph
$G$, $N(\{e, f\}) \, N(\emptyset) \le N(\{e\}) \, N(\{f\})$, where $N(X)$ counts the forests of
$G$ containing $X$ [Pe00], [GW04].
-/
@[category research open, AMS 5 60]
theorem uniform_forests_negative_association :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
      e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
      numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f} := by
  sorry

/-- The inequality holds with a factor $2$ on the right-hand side [BH20, Propositions 4.21 and
4.25]. -/
@[category research solved, AMS 5 60]
theorem uniform_forests_negative_association.variants.factor_two (V : Type) [Fintype V]
    (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    numForests G {e, f} * numForests G ∅ ≤ 2 * (numForests G {e} * numForests G {f}) := by
  sorry

/-- The conjecture holds for graphs with at most $8$ vertices, by computer [GW04, Theorem 1.5]. -/
@[category research solved, AMS 5 60]
theorem uniform_forests_negative_association.variants.card_le_eight (V : Type) [Fintype V]
    (hV : Fintype.card V ≤ 8) (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet)
    (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f} := by
  sorry

/-- The conjecture holds for the complete graph $K_n$ for all large $n$ [St11]. -/
@[category research solved, AMS 5 60]
theorem uniform_forests_negative_association.variants.complete :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ e f : Sym2 (Fin n), e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet →
      f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet → e ≠ f →
      numForests (⊤ : SimpleGraph (Fin n)) {e, f} * numForests (⊤ : SimpleGraph (Fin n)) ∅ ≤
        numForests (⊤ : SimpleGraph (Fin n)) {e} * numForests (⊤ : SimpleGraph (Fin n)) {f} := by
  sorry

/-- The analogue for spanning trees holds: for distinct edges $e$ and $f$, the edges of a
uniformly random spanning tree are negatively correlated [FM92]. For disconnected graphs both
sides vanish. -/
@[category research solved, AMS 5 60,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000056"]
theorem uniform_forests_negative_association.variants.spanning_tree (V : Type) [Fintype V]
    (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ {e, f} ⊆ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard ≤
      {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ e ∈ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet}.ncard := by
  sorry

end UniformForests
