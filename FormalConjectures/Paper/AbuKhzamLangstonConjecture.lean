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
# The Abu-Khzam–Langston immersion conjecture

A graph $H$ has a *weak immersion* in a graph $G$ if the vertices of $H$ can be mapped
injectively to vertices of $G$ so that the edges of $H$ correspond to pairwise edge-disjoint
paths of $G$ joining the images of their endpoints.

Abu-Khzam and Langston conjectured in 2003 that every graph $G$ contains a weak immersion of
the complete graph $K_{\chi(G)}$. This is the immersion analogue of Hadwiger's conjecture. It is
known for $\chi(G) \le 7$ and for graphs of independence number $2$, but is open in general.

*References:*
* [Open Problem Garden] *Coloring and immersion*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/coloring_and_immersion)
* [AL03] Abu-Khzam, F. N. and Langston, M. A. (2003). "Graph coloring and the immersion order."
  *Computing and Combinatorics*, LNCS 2697, pp. 394--403.
* [Da26] Dahlke, J. C. (2026). "The Abu-Khzam–Langston Conjecture for Graphs with $\alpha(G) = 2$."
  [arXiv:2605.28159](https://arxiv.org/abs/2605.28159)
-/

@[expose] public section

open SimpleGraph

namespace AbuKhzamLangstonConjecture

/--
`G` **weakly immerses** the complete graph $K_t$ if there are `t` distinct branch vertices and,
for every pair of them, a path of `G` joining them, such that paths for distinct pairs are
edge-disjoint.
-/
def WeaklyImmersesComplete {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ f : Fin t → V, Function.Injective f ∧
    ∃ p : (i j : Fin t) → G.Walk (f i) (f j),
      (∀ i j, i < j → (p i j).IsPath) ∧
      ∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') →
        (p i j).edges.Disjoint (p i' j').edges

/--
**The Abu-Khzam–Langston conjecture (2003).**

Every finite graph $G$ weakly immerses the complete graph $K_{\chi(G)}$.
-/
@[category research open, AMS 5]
theorem abu_khzam_langston_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ),
      G.chromaticNumber = t → WeaklyImmersesComplete G t := by
  sorry

/-- Every graph with a vertex weakly immerses $K_1$. -/
@[category test, AMS 5]
theorem weaklyImmersesComplete_one {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    WeaklyImmersesComplete G 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun _ => v, fun a b _ => Subsingleton.elim a b, fun _ _ => Walk.nil, ?_, ?_⟩
  · intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have := h
    simp only [Fin.lt_def] at this
    omega
  · intro i j i' j' h _ _
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.lt_def] at h
    omega

/-- Every graph weakly immerses $K_0$ (there are no branch vertices to choose). -/
@[category test, AMS 5]
theorem weaklyImmersesComplete_zero {V : Type*} (G : SimpleGraph V) :
    WeaklyImmersesComplete G 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end AbuKhzamLangstonConjecture
