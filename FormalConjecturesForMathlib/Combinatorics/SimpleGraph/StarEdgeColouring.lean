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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.ChromaticIndex
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Basic

@[expose] public section

/-!
# Star edge colourings

A *star edge colouring* of a graph is a proper edge colouring in which every path with four
edges and every cycle of length four uses at least three colours. In other words, no such path
or cycle is bichromatic.

## References

* [DMS13] Dvořák, Z., Mohar, B. and Šámal, R. (2013). "Star chromatic index." *J. Graph Theory*
  72(3), pp. 313--326. [arXiv:1011.3376](https://arxiv.org/abs/1011.3376)
-/

namespace SimpleGraph

/-- The set of colours assigned by `c` to the edges of the walk `p`. -/
def walkColors {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (c : G.edgeSet → Fin k)
    {a b : V} (p : G.Walk a b) : Finset (Fin k) :=
  p.edges.toFinset.attach.image fun e =>
    c ⟨e.1, p.edges_subset_edgeSet (List.mem_toFinset.mp e.2)⟩

/--
`c` is a **star edge-colouring** of `G`: it is a proper edge-colouring, no path with four
edges (five vertices) is bichromatic, and no cycle of length four is bichromatic.
-/
def IsStarEdgeColoring {V : Type*} [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (c : G.edgeSet → Fin k) : Prop :=
  G.IsProperEdgeColoring c ∧
  (∀ ⦃a b : V⦄ (p : G.Walk a b), p.IsPath → p.length = 4 → 3 ≤ (walkColors c p).card) ∧
  (∀ ⦃a : V⦄ (p : G.Walk a a), p.IsCycle → p.length = 4 → 3 ≤ (walkColors c p).card)

/-- `G` has a star edge-colouring with `k` colours. -/
def StarEdgeColorable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin k, IsStarEdgeColoring G c

/-- The edgeless graph on `Fin n` is star edge-colourable with one colour. -/
theorem bot_starEdgeColorable_one (n : ℕ) : StarEdgeColorable (⊥ : SimpleGraph (Fin n)) 1 := by
  refine ⟨fun _ => 0, ⟨fun e _ _ _ _ => ?_, ?_, ?_⟩⟩
  · have he := e.2
    revert he
    induction e.1 using Sym2.ind with
    | _ x y => simp
  · intro a b p _ _
    exact (p.adj_getVert_succ (i := 0) (by omega)).elim
  · intro a p _ _
    exact (p.adj_getVert_succ (i := 0) (by omega)).elim

/-- Giving every edge its own colour is a star edge-colouring. -/
theorem starEdgeColorable_card_edgeSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : StarEdgeColorable G (Fintype.card G.edgeSet) := by
  let e := Fintype.equivFin G.edgeSet
  have hinj : Function.Injective (fun x : G.edgeSet => e x) := e.injective
  have hcard : ∀ {a b : V} (p : G.Walk a b), p.edges.Nodup →
      (walkColors (fun x => e x) p).card = p.length := by
    intro a b p hnodup
    unfold walkColors
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, List.toFinset_card_of_nodup hnodup, Walk.length_edges]
    · intro x y hxy
      have h := hinj hxy
      exact Subtype.ext (congrArg (fun z : G.edgeSet => (z : Sym2 V)) h)
  refine ⟨fun x => e x, ⟨G.isProperEdgeColoring_of_injective hinj, ?_, ?_⟩⟩
  · intro a b p hp hl
    rw [hcard p hp.edges_nodup, hl]
    omega
  · intro a p hp hl
    rw [hcard p hp.isCircuit.isTrail.edges_nodup, hl]
    omega

/-- A star edge-colouring remains one after adding unused colours. -/
theorem starEdgeColorable_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k l : ℕ}
    (hkl : k ≤ l) (h : StarEdgeColorable G k) : StarEdgeColorable G l := by
  rcases h with ⟨c, hproper, hpath, hcycle⟩
  let c' : G.edgeSet → Fin l := fun e => Fin.castLE hkl (c e)
  refine ⟨c', ?_, ?_, ?_⟩
  · intro e₁ e₂ hne hadj heq
    exact hproper e₁ e₂ hne hadj (Fin.castLE_injective hkl heq)
  · intro a b p hp hl
    have hcard : (walkColors c' p).card = (walkColors c p).card := by
      have himg : walkColors c' p = (walkColors c p).image (Fin.castLE hkl) := by
        unfold walkColors c'
        rw [Finset.image_image]
        rfl
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hkl)]
    have := hpath p hp hl
    omega
  · intro a p hp hl
    have hcard : (walkColors c' p).card = (walkColors c p).card := by
      have himg : walkColors c' p = (walkColors c p).image (Fin.castLE hkl) := by
        unfold walkColors c'
        rw [Finset.image_image]
        rfl
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hkl)]
    have := hcycle p hp hl
    omega

end SimpleGraph
