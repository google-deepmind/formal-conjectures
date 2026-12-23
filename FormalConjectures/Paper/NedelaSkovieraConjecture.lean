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
# The Nedela–Škoviera conjecture

*References:*
* [NŠ96] R. Nedela and M. Škoviera, *Decompositions and reductions of snarks*,
  J. Graph Theory 22 (1996), 253–279.
* [ChŠ10] M. Chladný and M. Škoviera, *Factorisation of snarks*,
  Electron. J. Combin. 17 (2010), R32.
* [KMNŠ23] J. Karabáš, E. Máčajová, R. Nedela and M. Škoviera,
  *Cubic graphs with colouring defect 3*, 2023.
  [arXiv:2308.13639](https://arxiv.org/abs/2308.13639)
* [MRŠ24] J. Mazák, J. Rajník and M. Škoviera,
  *Strictly critical snarks with girth or cyclic connectivity equal to 6*, 2024.
  [arXiv:2406.16618](https://arxiv.org/abs/2406.16618)

A snark is a finite simple connected bridgeless cubic graph with chromatic
index $4$. An irreducible snark is a snark such that deleting the edges of
every nontrivial edge-cut leaves a $3$-edge-colourable graph. Nedela and
Škoviera proved that a snark is irreducible if and only if it is bicritical:
deleting any two distinct vertices leaves a $3$-edge-colourable graph
[NŠ96, Theorem 4.4 and Corollary 4.6]. The two notions are used
interchangeably below. They conjectured that every irreducible snark has
girth at most $6$. The stronger girth conjecture for all snarks was
disproved by Kochol. The restriction to irreducible snarks remains open
[KMNŠ23, Conjecture 4], [MRŠ24].
-/

@[expose] public section

open SimpleGraph

namespace NedelaSkovieraConjecture

variable {V : Type*}

/-- A finite graph is cubic when every vertex has degree $3$. -/
def IsCubic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v = 3

/-- A graph is bridgeless when no edge is a bridge. -/
def IsBridgeless (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

/-- A snark is a finite simple connected bridgeless cubic graph with chromatic index $4$. -/
def IsSnark [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ IsCubic G ∧ IsBridgeless G ∧ G.chromaticIndex = 4

/-- A snark is bicritical when deleting any two distinct vertices leaves a
$3$-edge-colourable graph. By Nedela and Škoviera, this is equivalent to
irreducibility. -/
def IsBicritical [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsSnark G ∧
    ∀ x y : V, x ≠ y → (G.induce {z | z ≠ x ∧ z ≠ y}).EdgeColorable 3

/-- An irreducible snark is a bicritical snark. -/
def IsIrreducibleSnark [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  IsBicritical G

/--
**The Nedela–Škoviera conjecture (1996).**

Every irreducible snark has girth at most $6$.

*References:* [NŠ96, Conjecture 1], [ChŠ10], [KMNŠ23, Conjecture 4], [MRŠ24].
-/
@[category research open, AMS 5]
theorem nedela_skoviera_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsIrreducibleSnark G → G.girth ≤ 6 := by
  sorry

/-- The Petersen graph is cubic. -/
@[category test, AMS 5]
theorem isCubic_petersenGraph : IsCubic petersenGraph :=
  petersenGraph_degree

/-- The complete graph $K_4$ is cubic. -/
@[category test, AMS 5]
theorem isCubic_completeGraph_four : IsCubic (⊤ : SimpleGraph (Fin 4)) := by
  intro v
  simp [(IsRegularOfDegree.top (V := Fin 4)).degree_eq v]

/-- $K_4$ is connected. -/
@[category test, AMS 5]
theorem connected_completeGraph_four : (⊤ : SimpleGraph (Fin 4)).Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h
    exact Reachable.refl u
  · exact Adj.reachable (by simp [top_adj, h])

/-- The colour of an unordered pair in the $1$-factorization of $K_4$. -/
def completeGraphFourColorPair (u v : Fin 4) : Fin 3 :=
  if u.1 + v.1 = 1 ∨ u.1 + v.1 = 5 then 0
  else if u.1 + v.1 = 2 ∨ u.1 + v.1 = 4 then 1
  else 2

@[category API, AMS 5]
lemma completeGraphFourColorPair_comm (u v : Fin 4) :
    completeGraphFourColorPair u v = completeGraphFourColorPair v u := by
  simp [completeGraphFourColorPair, Nat.add_comm]

/-- A proper $3$-edge-colouring of $K_4$: opposite edges receive the same colour. -/
def completeGraphFourColor (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) : Fin 3 :=
  Sym2.lift ⟨completeGraphFourColorPair, completeGraphFourColorPair_comm⟩ e.1

instance : DecidableRel (EdgesAdjacent (V := Fin 4)) := fun e f =>
  inferInstanceAs (Decidable (∃ v : Fin 4, v ∈ e ∧ v ∈ f))

/-- $K_4$ is $3$-edge-colourable. -/
@[category test, AMS 5]
theorem edgeColorable_completeGraph_four :
    (⊤ : SimpleGraph (Fin 4)).EdgeColorable 3 := by
  refine ⟨completeGraphFourColor, ?_⟩
  intro e f hef hadj
  revert e f hef hadj
  decide +kernel

/-- $K_4$ is not a snark: it is $3$-edge-colourable, so its chromatic index is not $4$. -/
@[category test, AMS 5]
theorem not_isSnark_completeGraph_four :
    ¬ IsSnark (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  have hle : (⊤ : SimpleGraph (Fin 4)).chromaticIndex ≤ 3 :=
    Nat.sInf_le edgeColorable_completeGraph_four
  have : (⊤ : SimpleGraph (Fin 4)).chromaticIndex = 4 := h.2.2.2
  omega

end NedelaSkovieraConjecture
