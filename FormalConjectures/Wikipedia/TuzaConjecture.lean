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
# Tuza's conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Tuza%27s_conjecture)
* [Tu90] Tuza, Zs. (1990). "A conjecture on triangles of graphs." *Graphs Combin.* 6,
  pp. 373--380.
* [Ha99] Haxell, P. E. (1999). "Packing and covering triangles in graphs." *Discrete Math.*
  195, pp. 251--254.
* [Wa26] Wang, S. (2026). "A Bound Below 2.8 for Tuza's Conjecture."
  [arXiv:2609.13831](https://arxiv.org/abs/2609.13831).
* [Ka26] Kandasamy, A. (2026). "Tuza's Conjecture for Graphs of Maximum Degree at Most 10."
  [arXiv:2610.15269](https://arxiv.org/abs/2610.15269).
* [Ja26] Jandhyala, V. (2026). "Tuza's conjecture for graphs with an independent set meeting every
  triangle." [doi:10.5281/zenodo.25158026](https://doi.org/10.5281/zenodo.25158026).
-/

@[expose] public section

namespace TuzaConjecture

variable {V : Type*}

/-- `C` is a **triangle cover** of `G`: a set of edges of `G` meeting every triangle of `G`.
Removing the edges of `C` from `G` leaves a triangle-free graph. -/
def IsTriangleCover (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  C ⊆ G.edgeSet ∧ ∀ t : Finset V, G.IsNClique 3 t → ∃ e ∈ C, ∀ x ∈ e, x ∈ t

/-- `T` is a **triangle packing** of `G`: a set of pairwise edge-disjoint triangles of `G`.
Two distinct triangles are edge-disjoint exactly when they share at most one vertex. -/
def IsTrianglePacking (G : SimpleGraph V) (T : Set (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ((t₁ : Set V) ∩ (t₂ : Set V)).ncard ≤ 1

/-- The **triangle covering number** `τ(G)`: the least number of edges meeting every triangle
of `G`. -/
noncomputable def triangleCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}

/-- The **triangle packing number** `ν(G)`: the greatest number of pairwise edge-disjoint
triangles of `G`. -/
noncomputable def trianglePackingNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}

/-- The empty set of edges covers all triangles of a triangle-free graph. -/
@[category API, AMS 5]
lemma isTriangleCover_empty (G : SimpleGraph V) (h : G.CliqueFree 3) :
    IsTriangleCover G (∅ : Set (Sym2 V)) := by
  refine ⟨Set.empty_subset _, fun t ht => ?_⟩
  exact absurd ht (h t)

/-- A triangle-free graph has triangle covering number zero. -/
@[category API, AMS 5]
lemma triangleCoverNumber_eq_zero (G : SimpleGraph V) (h : G.CliqueFree 3) :
    triangleCoverNumber G = 0 :=
  Nat.le_zero.mp (Nat.sInf_le ⟨∅, isTriangleCover_empty G h, Set.ncard_empty _⟩)

/--
Tuza's conjecture (1981): every finite graph $G$ satisfies $\tau(G) \le 2\nu(G)$,
where $\tau(G)$ is its triangle covering number and $\nu(G)$ is its triangle packing number.
The bound would be sharp, for example for $K_4$ and $K_5$.
-/
@[category research open, AMS 5]
theorem tuza_conjecture {V : Type} [Fintype V] (G : SimpleGraph V) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  sorry

/--
Haxell (1999): every finite graph satisfies $\tau(G) \le (66/23)\nu(G)$.

*Reference:* [Ha99].
-/
@[category research solved, AMS 5]
theorem tuza_conjecture.variants.haxell {V : Type} [Fintype V] (G : SimpleGraph V) :
    (triangleCoverNumber G : ℝ) ≤ 66 / 23 * trianglePackingNumber G := by
  sorry

/--
Wang (2026): every finite simple graph satisfies $\tau(G) \le (165/59)\nu(G)$.

*Reference:* [Wa26].
-/
@[category research solved, AMS 5]
theorem tuza_conjecture.variants.wang {V : Type} [Fintype V] (G : SimpleGraph V) :
    (triangleCoverNumber G : ℝ) ≤ 165 / 59 * trianglePackingNumber G := by
  sorry

/--
Kandasamy (2026): every finite simple graph with maximum degree at most $10$ satisfies
$\tau(G) \le 2\nu(G)$.

*Reference:* [Ka26].
-/
@[category research solved, AMS 5]
theorem tuza_conjecture.variants.maxDegree_le_ten {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 10) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  sorry

/--
Jandhyala (2026): if a finite graph $G$ has an independent set of at most four vertices that
meets every triangle, then $\tau(G) \le 2\nu(G)$. More generally the inequality holds when $G$
has an independent set $S$ meeting every triangle such that every vertex $x \notin S$ has at most
four neighbours in $S$, or lies on at most three edges $xy$ of $G - S$ with
$|N(x) \cap N(y) \cap S| \ge 2$.

*Reference:* [Ja26].
-/
@[category research solved, AMS 5]
theorem tuza_conjecture.variants.independent_transversal_card_le_four {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hS : G.IsIndepSet (S : Set V)) (hcard : S.card ≤ 4)
    (hmeet : ∀ t : Finset V, G.IsNClique 3 t → ∃ v ∈ t, v ∈ S) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  sorry

/--
**Tuza's conjecture for triangle-free graphs.**

A triangle-free graph needs no edges to cover its triangles, so the conjectured inequality
holds trivially.
-/
@[category test, AMS 5]
theorem tuza_conjecture.variants.triangle_free {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : G.CliqueFree 3) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  rw [triangleCoverNumber_eq_zero G h]
  exact Nat.zero_le _

end TuzaConjecture
