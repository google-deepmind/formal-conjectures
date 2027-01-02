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
# Bondy's conjecture on cyclic spanning subdigraphs of small cyclomatic number

A subdigraph is *cyclic* if every vertex lies on a directed cycle and every arc lies on a
directed cycle. Bondy conjectured that every loopless digraph $D$ all of whose strong components
are nontrivial (have at least two vertices) contains a cyclic spanning
subdigraph whose cyclomatic number is at most `α(D)`, the stability number of `D`.

The stability number `α(D)` is the maximum number of pairwise non-adjacent vertices, where two
vertices are adjacent if there is an arc between them in either direction. The cyclomatic number
of a weakly connected digraph is `|A| - |V| + 1`; for a digraph with `c` weak components it is
`|A| - |V| + c`.

Bessy and Thomassé showed that every nontrivial strong digraph `D` has a spanning subdigraph
which is a union of `α(D)` directed cycles, but such a union can be structurally complicated;
Bondy's conjecture asks for a spanning subdigraph of simple cyclic structure.

*References:*
* [Open Problem Garden] *Cyclic spanning subdigraph with small cyclomatic number*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/cyclic_spanning_subdigraph_with_small_cyclomatic_number)
* [B95] Bondy, J. A. (1995). "Basic graph theory: paths and circuits." In *Handbook of
  Combinatorics*, Vol. 1, 3–110. Elsevier.
-/

@[expose] public section

open SimpleGraph

namespace BondyCyclicSpanningSubdigraph

/-- The **underlying undirected simple graph** of a digraph `D` (loops ignored). -/
def underlyingGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (D.Adj u v ∨ D.Adj v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number of arcs of a finite digraph. -/
def arcCount {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => D.Adj p.1 p.2).card

/-- The number of weak components of a finite digraph. -/
noncomputable def weakComponents {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  Nat.card (underlyingGraph D).ConnectedComponent

/-- The **cyclomatic number** `|A(D)| - |V(D)| + c(D)` of a finite digraph. -/
noncomputable def cyclomaticNumber {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] : ℕ :=
  arcCount D + weakComponents D - Fintype.card V

/-- The **stability number** `α(D)`: the independence number of the underlying graph. -/
noncomputable def stabilityNumber {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  (underlyingGraph D).indepNum

/-- Every strong component of $D$ is **nontrivial**: for every vertex there is a distinct
vertex such that each is reachable from the other by a directed path. -/
def StrongComponentsNontrivial {V : Type*} (D : Digraph V) : Prop :=
  ∀ v, ∃ w, w ≠ v ∧ Relation.TransGen D.Adj v w ∧ Relation.TransGen D.Adj w v

/-- $H$ is a **cyclic** spanning subdigraph candidate: every vertex lies on a directed closed
walk of positive length, and every arc has a directed return path. -/
def IsCyclic {V : Type*} (H : Digraph V) : Prop :=
  (∀ v, Relation.TransGen H.Adj v v) ∧
    (∀ u v, H.Adj u v → Relation.TransGen H.Adj v u)

/--
**Bondy's conjecture.**

Every finite loopless digraph `D` all of whose strong components are nontrivial contains a cyclic
spanning subdigraph `H` with cyclomatic number at most `α(D)`.
-/
@[category research open, AMS 5]
theorem bondy_cyclic_spanning_subdigraph :
    ∀ {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) →
      StrongComponentsNontrivial D →
      ∃ H : Digraph V, ∃ _ : DecidableRel H.Adj,
        H ≤ D ∧ IsCyclic H ∧ cyclomaticNumber H ≤ stabilityNumber D := by
  sorry

/-- The directed $3$-cycle `0 → 1 → 2 → 0`. -/
def cycle3 : Digraph (Fin 3) where
  Adj u v := v = u + 1

instance : DecidableRel cycle3.Adj := fun u v => inferInstanceAs (Decidable (v = u + 1))

/-- The directed $3$-cycle has all strong components nontrivial. -/
@[category test, AMS 5]
theorem cycle3_strongComponentsNontrivial : StrongComponentsNontrivial cycle3 := by
  intro v
  have hne : v + 1 ≠ v := by fin_cases v <;> decide
  refine ⟨v + 1, hne, Relation.TransGen.single rfl, ?_⟩
  have h1 : cycle3.Adj (v + 1) (v + 1 + 1) := rfl
  have h2 : cycle3.Adj (v + 1 + 1) (v + 1 + 1 + 1) := rfl
  have h3 : v + 1 + 1 + 1 = v := by fin_cases v <;> decide
  have h := (Relation.TransGen.single h1).tail h2
  rwa [h3] at h

/-- The directed $3$-cycle is cyclic and has cyclomatic number $1 ≤ α$. -/
@[category test, AMS 5]
theorem cycle3_cyclomatic : IsCyclic cycle3 ∧ cyclomaticNumber cycle3 ≤ stabilityNumber cycle3 := by
  have hret : ∀ v : Fin 3, Relation.TransGen cycle3.Adj (v + 1) v := by
    intro v
    have h1 : cycle3.Adj (v + 1) (v + 1 + 1) := rfl
    have h2 : cycle3.Adj (v + 1 + 1) (v + 1 + 1 + 1) := rfl
    have h3 : v + 1 + 1 + 1 = v := by fin_cases v <;> decide
    have h := (Relation.TransGen.single h1).tail h2
    rwa [h3] at h
  refine ⟨⟨fun v => (Relation.TransGen.single
    (show cycle3.Adj v (v + 1) from rfl)).trans (hret v), ?_⟩, ?_⟩
  · intro u v huv
    change v = u + 1 at huv
    subst huv
    exact hret u
  · have ha : arcCount cycle3 = 3 := by decide
    have hconn : (underlyingGraph cycle3).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨0, fun v => ?_⟩
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl rfl⟩
      · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inr (show cycle3.Adj 2 0 from rfl)⟩
    have hc : weakComponents cycle3 = 1 := by
      unfold weakComponents
      have := hconn
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at this
      obtain ⟨v, hv⟩ := this
      have : Subsingleton (underlyingGraph cycle3).ConnectedComponent :=
        ⟨fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
          Quot.sound ((hv x).symm.trans (hv y))⟩
      have : Nonempty (underlyingGraph cycle3).ConnectedComponent := ⟨Quot.mk _ 0⟩
      exact Nat.card_unique
    have hs : 1 ≤ stabilityNumber cycle3 := by
      unfold stabilityNumber SimpleGraph.indepNum
      apply le_csSup
      · exact ⟨Fintype.card (Fin 3), by rintro n ⟨s, hs⟩; exact hs.card_eq ▸ s.card_le_univ⟩
      · exact ⟨{0}, by simp [SimpleGraph.isNIndepSet_iff]⟩
    unfold cyclomaticNumber
    simp only [Fintype.card_fin]
    omega

end BondyCyclicSpanningSubdigraph
