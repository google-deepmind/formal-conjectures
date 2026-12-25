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
# Matching cuts and girth

*References:*
* [Open Problem Garden, Matching cut and girth]
  (http://openproblemgarden.org/op/matching_cut_and_girth)
* [BFP11] Bonsma, P., Farley, A. and Proskurowski, A. (2011). "Extremal graphs having no
  matching cuts." *J. Graph Theory*.
* [C84] Chvátal, V. (1984). "Recognizing decomposable graphs." *J. Graph Theory* 8, pp. 51--53.
-/

@[expose] public section

open SimpleGraph

namespace MatchingCutAndGirth

variable {V : Type*}

/-- A set $M$ of edges of $G$ is a **matching** if no two distinct edges of $M$ share a
vertex. -/
def IsMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v, v ∈ e → v ∉ f

/-- $G$ has a **matching-cut** if there is a nonempty proper set $S$ of vertices such that the
set of edges with one end in $S$ and the other end outside $S$ is a matching. Graphs with a
matching-cut are called decomposable. -/
def HasMatchingCut (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, S.Nonempty ∧ S ≠ Set.univ ∧
    IsMatching G {e | e ∈ G.edgeSet ∧ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)}

/--
**Matching cuts and girth** (Open Problem Garden).

For every $d$, does there exist a $g$ such that every graph with average degree smaller than
$d$ and girth at least $g$ has a matching-cut?

It is known that every graph with $|E| < 3(|V| - 1)/2$ is decomposable [BFP11]. The girth is
the extended girth, so forests have infinite girth.
-/
@[category research open, question, AMS 5]
theorem matching_cut_and_girth :
    ∀ d : ℕ, ∃ g : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 0 < Fintype.card V →
      2 * G.edgeFinset.card < d * Fintype.card V → (g : ℕ∞) ≤ G.egirth →
      HasMatchingCut G := by
  sorry

/-- The single edge of $K_2$ is a matching-cut, separating its two vertices. -/
@[category test, AMS 5]
theorem hasMatchingCut_completeGraph_two : HasMatchingCut (completeGraph (Fin 2)) := by
  refine ⟨{0}, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
    simp at this
  · intro e he
    exact he.1
  · rintro e ⟨-, u, hu, v, hv, rfl⟩ f ⟨-, u', hu', v', hv', rfl⟩ hef w hw hwf
    simp only [Set.mem_singleton_iff] at hu hu'
    subst hu; subst hu'
    have hv1 : v = 1 := by
      fin_cases v
      · exact absurd rfl hv
      · rfl
    have hv1' : v' = 1 := by
      fin_cases v'
      · exact absurd rfl hv'
      · rfl
    subst hv1; subst hv1'
    exact hef rfl

/-- The triangle has no matching-cut: every nonempty proper set of vertices has a cut
consisting of two edges meeting at a vertex. -/
@[category test, AMS 5]
theorem not_hasMatchingCut_completeGraph_three :
    ¬ HasMatchingCut (completeGraph (Fin 3)) := by
  rintro ⟨S, ⟨x, hx⟩, hS, -, hm⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra h
    push Not at h
    exact hS (Set.eq_univ_of_forall h)
  obtain ⟨z, hzx, hzy⟩ : ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by
    have hlt : ({x, y} : Finset (Fin 3)).card < Fintype.card (Fin 3) := by
      have := Finset.card_le_two (a := x) (b := y)
      simp only [Fintype.card_fin]; omega
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨z, hz.1, hz.2⟩
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  by_cases hz : z ∈ S
  · have e1 : s(x, y) ∈ {e | e ∈ (completeGraph (Fin 3)).edgeSet ∧
        ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)} := ⟨by simp [hxy], x, hx, y, hy, rfl⟩
    have e2 : s(z, y) ∈ {e | e ∈ (completeGraph (Fin 3)).edgeSet ∧
        ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)} := ⟨by simp [hzy], z, hz, y, hy, rfl⟩
    have hne : s(x, y) ≠ s(z, y) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hzx h1.symm
      · exact hxy h1
    exact hm _ e1 _ e2 hne y (by simp) (by simp)
  · have e1 : s(x, y) ∈ {e | e ∈ (completeGraph (Fin 3)).edgeSet ∧
        ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)} := ⟨by simp [hxy], x, hx, y, hy, rfl⟩
    have e2 : s(x, z) ∈ {e | e ∈ (completeGraph (Fin 3)).edgeSet ∧
        ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)} := ⟨by simp [hzx.symm], x, hx, z, hz, rfl⟩
    have hne : s(x, y) ≠ s(x, z) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hzy h2.symm
      · exact hz (h1 ▸ hx)
    exact hm _ e1 _ e2 hne x (by simp) (by simp)

end MatchingCutAndGirth
