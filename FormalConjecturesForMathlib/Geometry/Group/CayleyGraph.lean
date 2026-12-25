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

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Cayley graphs and one-endedness of groups

This file defines the undirected Cayley graph `Group.cayleyGraph` of a group with respect to a
subset of generators, together with one-endedness (`Group.IsOneEnded`) and basic connectivity API.
-/

@[expose] public section

namespace Group

/-- The undirected Cayley graph of a group $G$ with respect to a subset $S \subseteq G$.
Two distinct elements $x, y \in G$ are adjacent iff $x^{-1} y \in S$ or $y^{-1} x \in S$. -/
def cayleyGraph (G : Type*) [Group G] (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel fun x y => x⁻¹ * y ∈ S

/-- A group is one-ended (with respect to a generating set $S$) if it is infinite and deleting any
finite set of vertices leaves at most one infinite connected component in the Cayley graph. -/
def IsOneEnded (G : Type*) [Group G] (S : Set G) : Prop :=
  Infinite G ∧ ∀ F : Set G, F.Finite →
    { c : ((cayleyGraph G S).induce Fᶜ).ConnectedComponent | Infinite c.supp }.Subsingleton

lemma cayleyGraph_adj {G : Type*} [Group G] {S : Set G} (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) {x y : G} :
    (cayleyGraph G S).Adj x y ↔ x⁻¹ * y ∈ S := by
  constructor
  · intro h
    have h' := (SimpleGraph.fromRel_adj _ _ _).1 h
    rcases h'.2 with hxy | hyx
    · exact hxy
    · have hinv : (y⁻¹ * x)⁻¹ ∈ S := hsymm _ hyx
      simpa [mul_inv_rev] using hinv
  · intro h
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl h⟩
    intro hxy
    subst hxy
    exact h1 (by simpa using h)

lemma cayleyGraph_adj_mul_left {G : Type*} [Group G] {S : Set G} (a x y : G) :
    (cayleyGraph G S).Adj x y → (cayleyGraph G S).Adj (a * x) (a * y) := by
  intro h
  have h' := (SimpleGraph.fromRel_adj _ _ _).1 h
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, ?_⟩
  · intro heq
    exact h'.1 (mul_left_cancel heq)
  · simpa [mul_inv_rev, mul_assoc] using h'.2

/-- Left multiplication by `a` is an automorphism of the Cayley graph. -/
def cayleyGraphLeftMulHom {G : Type*} [Group G] (S : Set G) (a : G) :
    cayleyGraph G S →g cayleyGraph G S where
  toFun x := a * x
  map_rel' := cayleyGraph_adj_mul_left a _ _

lemma cayleyGraph_reachable_one {G : Type*} [Group G] {S : Set G} (h1 : (1 : G) ∉ S)
    (hgen : Subgroup.closure S = ⊤) (g : G) :
    (cayleyGraph G S).Reachable 1 g := by
  have hg : g ∈ Subgroup.closure S := by simp [hgen]
  refine Subgroup.closure_induction (p := fun x _ => (cayleyGraph G S).Reachable 1 x)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
    exact SimpleGraph.Adj.reachable <|
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨hx1.symm, Or.inl (by simpa using hx)⟩
  · exact SimpleGraph.Reachable.refl _
  · intro x y _ _ hx hy
    have hy' : (cayleyGraph G S).Reachable (x * 1) (x * y) :=
      hy.map (cayleyGraphLeftMulHom S x)
    exact hx.trans (by simpa using hy')
  · intro x _ hx
    have hx' : (cayleyGraph G S).Reachable (x⁻¹ * 1) (x⁻¹ * x) :=
      hx.map (cayleyGraphLeftMulHom S x⁻¹)
    exact (by simpa using hx' : (cayleyGraph G S).Reachable x⁻¹ 1).symm

end Group
