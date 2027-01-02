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
# Problem 15.1(a,b)

by A. Abdollahi

The problem is attributed to P. Longobardi, M. Maj and A. H. Rhemtulla.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.1(a,b).
-/

@[expose] public section

namespace Kourovka.«15.1»

/-- The group $G$ belongs to the variety $\mathcal{V}(w)$ defined by the law $w = 1$. -/
def SatisfiesWord {n : ℕ} (w : FreeGroup (Fin n)) (G : Type*) [Group G] : Prop :=
  ∀ s : Fin n → G, FreeGroup.lift s w = 1

/--
The group $G$ belongs to $\mathcal{V}(w^*)$: for any infinite subsets $S_1, \ldots, S_n$ there
exist $s_i \in S_i$ such that $w(s_1, \ldots, s_n) = 1$.
-/
def InStarClass {n : ℕ} (w : FreeGroup (Fin n)) (G : Type*) [Group G] : Prop :=
  ∀ S : Fin n → Set G, (∀ i, (S i).Infinite) →
    ∃ s : Fin n → G, (∀ i, s i ∈ S i) ∧ FreeGroup.lift s w = 1

/--
The group $G$ belongs to $\mathcal{V}(w^\#)$: for any infinite subsets $S_1, \ldots, S_n$ there
exist $s_i \in S_i$ such that the subgroup $\langle s_1, \ldots, s_n \rangle$ belongs to
$\mathcal{V}(w)$.
-/
def InSharpClass {n : ℕ} (w : FreeGroup (Fin n)) (G : Type*) [Group G] : Prop :=
  ∀ S : Fin n → Set G, (∀ i, (S i).Infinite) →
    ∃ s : Fin n → G, (∀ i, s i ∈ S i) ∧ SatisfiesWord w (Subgroup.closure (Set.range s))

/--
Let $w = w(x_1, \ldots, x_n)$ be a group word in $n$ variables, and $\mathcal{V}(w)$ the variety
of groups defined by the law $w = 1$. Is there some word $w$ and an infinite group $G$ such that
$G \in \mathcal{V}(w^\#)$ but $G \notin \mathcal{V}(w)$?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_1.parts.i :
    ∃ (n : ℕ) (w : FreeGroup (Fin n)) (G : Type) (_ : Group G),
      0 < n ∧ Infinite G ∧ InSharpClass w G ∧ ¬ SatisfiesWord w G := by
  sorry

/--
Let $w = w(x_1, \ldots, x_n)$ be a group word in $n$ variables. Is there some word $w$ and an
infinite group $G$ such that $G \in \mathcal{V}(w^*)$ but $G \notin \mathcal{V}(w^\#)$?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_1.parts.ii :
    ∃ (n : ℕ) (w : FreeGroup (Fin n)) (G : Type) (_ : Group G),
      0 < n ∧ Infinite G ∧ InStarClass w G ∧ ¬ InSharpClass w G := by
  sorry

/-- Every group in $\mathcal{V}(w^\#)$ belongs to $\mathcal{V}(w^*)$. -/
@[category test, AMS 20]
theorem inStarClass_of_inSharpClass {n : ℕ} {w : FreeGroup (Fin n)} {G : Type*} [Group G]
    (h : InSharpClass w G) : InStarClass w G := by
  intro S hS
  obtain ⟨s, hs, hw⟩ := h S hS
  let H := Subgroup.closure (Set.range s)
  let t : Fin n → H := fun i => ⟨s i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  refine ⟨s, hs, ?_⟩
  have ht : FreeGroup.lift t w = 1 := hw t
  have hc : H.subtype.comp (FreeGroup.lift t) = FreeGroup.lift s := by
    ext i
    simp [t]
  rw [← hc]
  simp [ht]

end Kourovka.«15.1»
