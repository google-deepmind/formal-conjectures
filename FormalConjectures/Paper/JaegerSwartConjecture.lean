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
# The Jaeger–Swart conjecture

Jaeger and Swart conjectured that every snark has cyclic edge-connectivity at most `6`.
The companion girth conjecture, that every snark has girth at most `6`, was disproved by
Kochol in 1996. The cyclic-connectivity statement remains open.

*References:*
* [JS80] Jaeger, F. and Swart, T. (1980). "Conjecture 1 and Conjecture 2."
  *Ann. Discrete Math.* 9, p. 305.
* [Ko96] Kochol, M. (1996). "Snarks without small cycles."
  *J. Combin. Theory Ser. B* 67, pp. 34--47.
* [MM26] Máčajová, E. and Mazák, J. (2026). "On covering cubic graphs with three perfect
  matchings." arXiv:2509.05501v2.
* [MRS25] Mazák, J., Rajník, J. and Škoviera, M. (2025). "Strictly critical snarks with
  girth or cyclic connectivity equal to 6." *Discrete Math.* 348, 114827.
  arXiv:2406.16618.
-/

@[expose] public section

open SimpleGraph

namespace JaegerSwartConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph is **cubic** if every vertex has degree `3`. -/
def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v = 3

/-- A connected component of `G` **contains a cycle** if the subgraph induced by that
component is not acyclic. -/
def ComponentHasCycle (G : SimpleGraph V) (c : G.ConnectedComponent) : Prop :=
  ¬ (G.induce c.supp).IsAcyclic

/-- A finite set of edges is a **cycle-separating cut** if every member is an edge of `G`
and deleting those edges leaves at least two connected components that contain cycles. -/
def IsCycleSeparatingEdgeCut (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ S, e ∈ G.edgeSet) ∧
    ∃ c₁ c₂ : (G.deleteEdges (S : Set (Sym2 V))).ConnectedComponent,
      c₁ ≠ c₂ ∧
        ComponentHasCycle (G.deleteEdges (S : Set (Sym2 V))) c₁ ∧
        ComponentHasCycle (G.deleteEdges (S : Set (Sym2 V))) c₂

/-- `G` is **cyclically `k`-edge-connected** if every cycle-separating edge cut has size at
least `k`. -/
def IsCyclicallyEdgeConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset (Sym2 V), IsCycleSeparatingEdgeCut G S → k ≤ S.card

/-- The **cyclic edge-connectivity** of `G` is the least size of a cycle-separating edge cut,
or `⊤` if `G` has no cycle-separating edge cut. -/
noncomputable def cyclicEdgeConnectivity (G : SimpleGraph V) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ S : Finset (Sym2 V),
    IsCycleSeparatingEdgeCut G S ∧ (S.card : ℕ∞) = n}

/-- A **snark** is a finite simple connected cubic graph of girth at least `5` that is
cyclically `4`-edge-connected and has chromatic index `4`. -/
def IsSnark (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ IsCubic G ∧ 5 ≤ G.girth ∧
    IsCyclicallyEdgeConnected G 4 ∧ G.chromaticIndex = 4

/--
**The Jaeger–Swart conjecture (1980).**

Every snark has cyclic edge-connectivity at most `6`.

*Reference:* [JS80, Conjecture 2].
-/
@[category research open, AMS 5]
theorem jaeger_swart_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsSnark G → cyclicEdgeConnectivity G ≤ 6 := by
  sorry

/-- The Petersen graph is cubic. -/
@[category test, AMS 5]
theorem isCubic_petersenGraph : IsCubic petersenGraph :=
  petersenGraph_degree

/-- Cyclic edge-connectivity is monotone: a cyclically `k`-edge-connected graph is
cyclically `m`-edge-connected whenever `m ≤ k`. -/
@[category API, AMS 5]
theorem isCyclicallyEdgeConnected_of_le {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    (hmk : m ≤ k) (hG : IsCyclicallyEdgeConnected G k) :
    IsCyclicallyEdgeConnected G m :=
  fun S hS => hmk.trans (hG S hS)

/-- The complete graph `K_4` is not a snark, because its girth is `3`. -/
@[category test, AMS 5]
theorem not_isSnark_completeGraph_four :
    ¬ IsSnark (completeGraph (Fin 4)) := by
  intro h
  have hgirth : (completeGraph (Fin 4)).girth = 3 := by
    rw [completeGraph_eq_top]
    refine girth_top ?_
    simp [ENat.card_eq_coe_fintype_card]
    decide
  have : 5 ≤ 3 := hgirth ▸ h.2.2.1
  omega

omit [Fintype V] [DecidableEq V] in
/-- The empty graph has no cycle-separating edge cut, so its cyclic edge-connectivity is
infinite. -/
@[category test, AMS 5]
theorem cyclicEdgeConnectivity_bot :
    cyclicEdgeConnectivity (⊥ : SimpleGraph V) = ⊤ := by
  have hcut : ∀ S : Finset (Sym2 V),
      ¬ IsCycleSeparatingEdgeCut (⊥ : SimpleGraph V) S := by
    intro S hS
    obtain ⟨c, -, -, hc, -⟩ := hS.2
    refine hc ?_
    have hbot :
        (((⊥ : SimpleGraph V).deleteEdges (S : Set (Sym2 V))).induce c.supp) = ⊥ := by
      ext x y
      simp [deleteEdges]
      rfl
    rw [hbot]
    exact isAcyclic_bot

  have hempty :
      {n : ℕ∞ | ∃ S : Finset (Sym2 V),
        IsCycleSeparatingEdgeCut (⊥ : SimpleGraph V) S ∧ (S.card : ℕ∞) = n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨S, hS, -⟩
    exact hcut S hS
  simp [cyclicEdgeConnectivity, hempty]

omit [DecidableEq V] in
/-- Every snark is cyclically `4`-edge-connected, so its cyclic edge-connectivity is at
least `4`. -/
@[category test, AMS 5]
theorem IsSnark.four_le_cyclicEdgeConnectivity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSnark G) : (4 : ℕ∞) ≤ cyclicEdgeConnectivity G := by
  refine le_sInf ?_
  rintro n ⟨S, hS, rfl⟩
  exact_mod_cast hG.2.2.2.1 S hS

end JaegerSwartConjecture
