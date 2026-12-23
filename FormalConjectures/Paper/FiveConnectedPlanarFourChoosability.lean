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
# 4-choosability of 5-connected planar graphs

*References:*
* [We] D. B. West, *Open Problems – Graph Theory and Combinatorics*,
  [List Coloring](https://dwest.web.illinois.edu/openp/).
* [Vo93] M. Voigt, *List colourings of planar graphs*, Discrete Math. 120 (1993), 215–219.
* [Th94] C. Thomassen, *Every planar graph is 5-choosable*, J. Combin. Theory Ser. B 62
  (1994), 180–181.
* [Ha22] M. Hasanvand, Problem 6.11, asking whether a 5-connected planar graph can fail
  to be 4-choosable.
* [TB26] Five-connected planar graphs with Alon–Tarsi number five,
  [doi:10.5281/zenodo.24494466](https://doi.org/10.5281/zenodo.24494466), 24 November 2026.

Thomassen proved that every planar graph is $5$-choosable, and Voigt constructed a
planar graph that is not $4$-choosable. Every known planar graph that is not
$4$-choosable fails to be $5$-connected. West's list records the question whether
every $5$-connected planar graph is $4$-choosable. A positive answer would imply
the Four Colour Theorem. The November 2026 note constructs $5$-connected planar
triangulations of Alon–Tarsi number $5$ and records that the choosability question
remains open.
-/

@[expose] public section

open SimpleGraph

namespace FiveConnectedPlanarFourChoosability

variable {V W : Type*}

/-- A **subdivision model** of `H` in `G`: an injective map of the vertices of `H`
to branch vertices of `G`, together with a path for each edge of `H` whose
internal vertices avoid the branch vertices and the internal vertices of every
other such path. -/
structure IsSubdivisionModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')) : Prop where
  injective : Function.Injective f
  isPath : ∀ w w' h, (P w w' h).IsPath
  internal_avoid : ∀ w w' h x, x ∈ (P w w' h).support.tail.dropLast → x ∉ Set.range f
  internal_disjoint : ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
    ∀ x, x ∈ (P w₁ w₁' h₁).support.tail.dropLast → x ∉ (P w₂ w₂' h₂).support.tail.dropLast

/-- `G` contains a **subdivision** of `H`. -/
def ContainsSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), IsSubdivisionModel H G f P

/-- A finite simple graph is **planar** when it contains neither a subdivision of
$K_5$ nor a subdivision of $K_{3,3}$. This is Kuratowski's theorem. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ¬ ContainsSubdivision (⊤ : SimpleGraph (Fin 5)) G ∧
    ¬ ContainsSubdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- `G` is **$4$-choosable** when every assignment of at least four colours to
each vertex admits a proper colouring that uses only colours from those lists. -/
def IsFourChoosable (G : SimpleGraph V) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, 4 ≤ (L v).card) →
    ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/--
**4-choosability of 5-connected planar graphs.**

Is every finite $5$-connected planar graph $4$-choosable?
-/
@[category research open, question, AMS 5]
theorem five_connected_planar_four_choosability :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsKConnected G 5 → IsPlanar G → IsFourChoosable G := by
  sorry

/-- The identity map with one-edge paths is a subdivision model of `G` in itself. -/
@[category API, AMS 5]
lemma containsSubdivision_self (G : SimpleGraph V) : ContainsSubdivision G G := by
  refine ⟨id, fun u v h => Walk.cons h Walk.nil, ⟨Function.injective_id, fun u v h => ?_,
    fun u v h x hx => ?_, fun u₁ v₁ h₁ u₂ v₂ h₂ _ x hx => ?_⟩⟩
  · exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj h)
  · simp at hx
  · simp at hx

/-- A graph on fewer vertices than `H` contains no subdivision of `H`. -/
@[category API, AMS 5]
lemma not_containsSubdivision_of_card_lt [Fintype V] [Fintype W]
    (H : SimpleGraph W) (G : SimpleGraph V) (hcard : Fintype.card V < Fintype.card W) :
    ¬ ContainsSubdivision H G := by
  rintro ⟨f, _, hf⟩
  exact (Nat.not_le_of_gt hcard) (Fintype.card_le_of_injective f hf.injective)

/-- A graph on at most four vertices is planar. -/
@[category API, AMS 5]
lemma isPlanar_of_card_le_four [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 4) : IsPlanar G := by
  constructor
  · exact not_containsSubdivision_of_card_lt _ _ (Nat.lt_succ_of_le hcard)
  · refine not_containsSubdivision_of_card_lt _ _ ?_
    have hK : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
    omega

/-- A graph on at most five vertices is not $5$-connected. -/
@[category API, AMS 5]
lemma not_five_connected_of_card_le_five [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 5) : ¬ IsKConnected G 5 :=
  not_isKConnected_of_card_le hcard

/-- $K_5$ is not planar. -/
@[category API, AMS 5]
lemma not_isPlanar_completeGraph_five : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  intro h
  exact h.1 (containsSubdivision_self _)

/-- $K_4$ is planar. -/
@[category API, AMS 5]
lemma isPlanar_completeGraph_four : IsPlanar (⊤ : SimpleGraph (Fin 4)) :=
  isPlanar_of_card_le_four _ (by simp)

/-- $K_6$ is $5$-connected. -/
@[category API, AMS 5]
lemma isKConnected_completeGraph_six : IsKConnected (⊤ : SimpleGraph (Fin 6)) 5 := by
  refine ⟨by simp, ?_⟩
  intro S hS
  have hcard : 1 < Fintype.card { v : Fin 6 // v ∈ ((S : Set (Fin 6))ᶜ) } := by
    have hSc : S.card ≤ 4 := Nat.lt_succ_iff.mp hS
    have hrem : Fintype.card { v : Fin 6 // v ∉ S } = 6 - S.card := by
      simp [Fintype.card_subtype_compl]
    have : Fintype.card { v : Fin 6 // v ∈ ((S : Set (Fin 6))ᶜ) } = 6 - S.card := by
      simp
    omega
  have : Nontrivial { v : Fin 6 // v ∈ ((S : Set (Fin 6))ᶜ) } :=
    Fintype.one_lt_card_iff_nontrivial.mp hcard
  simp [induce_top]

/-- A partial list colouring of a finite vertex set whose lists are at least as
large as the set. -/
@[category API, AMS 5]
lemma exists_partial_list_coloring [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset ℕ) (s : Finset V)
    (hL : ∀ v ∈ s, s.card ≤ (L v).card) :
    ∃ c : V → ℕ,
      (∀ v ∈ s, c v ∈ L v) ∧ ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp, by simp⟩
  | insert v s hv ih =>
    have hL' : ∀ w ∈ s, s.card ≤ (L w).card := by
      intro w hw
      have hw' : w ∈ insert v s := Finset.mem_insert_of_mem hw
      have hcard : (insert v s).card = s.card + 1 := Finset.card_insert_of_notMem hv
      have := hL w hw'
      rw [hcard] at this
      exact Nat.le_of_succ_le this
    obtain ⟨c, hcL, hcAdj⟩ := ih hL'
    let forbidden : Finset ℕ := (s.filter fun w => G.Adj v w).image c
    have hforb : forbidden.card ≤ s.card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have hLv : s.card + 1 ≤ (L v).card := by
      simpa [Finset.card_insert_of_notMem hv] using hL v (Finset.mem_insert_self v s)
    have hlt : forbidden.card < (L v).card :=
      Nat.lt_of_le_of_lt hforb (Nat.lt_of_succ_le hLv)
    obtain ⟨a, ha⟩ := Finset.sdiff_nonempty_of_card_lt_card hlt
    refine ⟨Function.update c v a, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa using (Finset.mem_sdiff.mp ha).1
      · have hne : w ≠ v := fun h => hv (h ▸ hw)
        simpa [hne] using hcL w hw
    · intro u hu w hw hadj
      rcases Finset.mem_insert.mp hu with hu | hu <;> rcases Finset.mem_insert.mp hw with hw | hw
      · cases hu; cases hw; exact (G.ne_of_adj hadj rfl).elim
      · cases hu
        have hwv : w ≠ v := fun h => hv (h ▸ hw)
        have hmem : c w ∈ forbidden :=
          Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩, rfl⟩
        have hne : a ≠ c w := fun heq => (Finset.mem_sdiff.mp ha).2 (heq ▸ hmem)
        simpa [hwv] using hne
      · cases hw
        have huv : u ≠ v := fun h => hv (h ▸ hu)
        have hmem : c u ∈ forbidden :=
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩, rfl⟩
        have hne : a ≠ c u := fun heq => (Finset.mem_sdiff.mp ha).2 (heq ▸ hmem)
        simpa [huv] using hne.symm
      · have huv : u ≠ v := fun h => hv (h ▸ hu)
        have hwv : w ≠ v := fun h => hv (h ▸ hw)
        simpa [huv, hwv] using hcAdj u hu w hw hadj

/-- A greedy colouring from lists of size at least the number of vertices. -/
@[category API, AMS 5]
lemma exists_coloring_of_card_le_list_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset ℕ) (hL : ∀ v, Fintype.card V ≤ (L v).card) :
    ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v := by
  obtain ⟨c, hcL, hcAdj⟩ :=
    exists_partial_list_coloring G L Finset.univ (fun v _ => by simpa using hL v)
  exact ⟨Coloring.mk c fun {u v} hadj => hcAdj u (Finset.mem_univ u) v (Finset.mem_univ v) hadj,
    fun v => hcL v (Finset.mem_univ v)⟩

/-- Every graph on at most four vertices is $4$-choosable. -/
@[category API, AMS 5]
lemma isFourChoosable_of_card_le_four [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≤ 4) : IsFourChoosable G := by
  intro L hL
  exact exists_coloring_of_card_le_list_card G L fun v => hcard.trans (hL v)

/-- $K_4$ is $4$-choosable. -/
@[category API, AMS 5]
lemma isFourChoosable_completeGraph_four : IsFourChoosable (⊤ : SimpleGraph (Fin 4)) :=
  isFourChoosable_of_card_le_four _ (by simp)

end FiveConnectedPlanarFourChoosability
