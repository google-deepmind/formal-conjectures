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
# Acyclic list colouring of planar graphs

*References:*
* [Open Problem Garden, Acyclic list colouring of planar graphs]
  (http://www.openproblemgarden.org/op/acyclic_list_colouring_of_planar_graphs)
* [B79] O. V. Borodin, *On acyclic colorings of planar graphs*, Discrete Math. 25 (1979),
  211--236.
* [BFKRS02] O. V. Borodin, D. G. Fon-Der-Flaass, A. V. Kostochka, A. Raspaud and E. Sopena,
  *Acyclic list 7-coloring of planar graphs*, J. Graph Theory 40 (2002), 83--90.
* [T94] C. Thomassen, *Every planar graph is 5-choosable*, J. Combin. Theory Ser. B 62 (1994),
  180--181.
-/

@[expose] public section

open SimpleGraph

namespace AcyclicListColouringPlanarGraphs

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

/-- $K_5$ is not planar. -/
@[category API, AMS 5]
lemma not_isPlanar_completeGraph_five : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  intro h
  exact h.1 (containsSubdivision_self _)

/-- A colouring `c` of `G` is **acyclic** if it is proper and no cycle of `G` is coloured
with only two colours. -/
def IsAcyclicColouring {C : Type*} (G : SimpleGraph V) (c : V → C) : Prop :=
  (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧
    ∀ (v : V) (w : G.Walk v v), w.IsCycle →
      ¬ ∃ a b : C, ∀ u ∈ w.support, c u = a ∨ c u = b

/-- `G` is **acyclically `k`-choosable** if for every assignment of lists of `k` colours to
the vertices there is an acyclic colouring using a colour from each vertex's list. -/
def IsAcyclicallyKChoosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ IsAcyclicColouring G c

/--
**Acyclic list colouring of planar graphs** (Borodin--Fon-Der-Flaass--Kostochka--Raspaud--Sopena,
2002).

Every finite planar graph is acyclically $5$-choosable.

A positive answer would strengthen both Borodin's theorem that every planar graph is acyclically
$5$-colourable [B79] and Thomassen's theorem that every planar graph is $5$-choosable [T94].
Borodin, Fon-Der-Flaass, Kostochka, Raspaud and Sopena proved that every planar graph is
acyclically $7$-choosable [BFKRS02].
-/
@[category research open, AMS 5]
theorem acyclic_list_colouring_planar_graphs :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), IsPlanar G → IsAcyclicallyKChoosable G 5 := by
  sorry

/-- The cycle graph $C_3$ is planar. -/
@[category test, AMS 5]
theorem isPlanar_cycleGraph_three : IsPlanar (cycleGraph 3) :=
  isPlanar_of_card_le_four _ (by simp)

/-- $K_5$ is not planar. -/
@[category test, AMS 5]
theorem not_isPlanar_completeGraph_five' : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) :=
  not_isPlanar_completeGraph_five

/-- Colouring each vertex of a graph with no edges by its own vertex is acyclic, since such a
graph has no cycles. -/
@[category test, AMS 5]
theorem isAcyclicColouring_bot_id : IsAcyclicColouring (⊥ : SimpleGraph (Fin 3)) id := by
  refine ⟨fun u v h => h.elim, fun v w hw => ?_⟩
  cases w with | nil => simp at hw | cons h w => simp at h

/-- A graph with no edges is acyclically $1$-choosable. -/
@[category test, AMS 5]
theorem isAcyclicallyKChoosable_bot : IsAcyclicallyKChoosable (⊥ : SimpleGraph (Fin 3)) 1 := by
  intro L hL
  choose c hc using fun v => Finset.card_pos.mp (by rw [hL v]; decide : 0 < (L v).card)
  refine ⟨c, hc, fun u v h => h.elim, fun v w hw => ?_⟩
  cases w with | nil => simp at hw | cons h w => simp at h

end AcyclicListColouringPlanarGraphs
