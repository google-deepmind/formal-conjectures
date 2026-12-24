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
# Seymour's self-minor conjecture

Seymour conjectured that every infinite graph is a proper minor of itself. Oporowski [Op90]
constructed a counterexample of size continuum. The conjecture remains open for countable graphs.
Pitz [Pi26] proved that the countable case is equivalent to Thomas's conjecture [Th89] that the
countable graphs are well-quasi-ordered by the minor relation. Georgakopoulos [Ge25] proved that
every infinite graph without a ray is a proper minor of itself.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/seymours_self_minor_conjecture)
* [Op90] Oporowski, B. (1990). "A counterexample to Seymour's self-minor conjecture."
  *J. Graph Theory* 14, pp. 521--524.
  [doi:10.1002/jgt.3190140502](https://doi.org/10.1002/jgt.3190140502)
* [Th89] Thomas, R. (1989). "Well-quasi-ordering infinite graphs with forbidden finite planar
  minor." *Trans. Amer. Math. Soc.* 312, pp. 279--313.
* [Ge25] Georgakopoulos, A. (2025). "On better-quasi-ordering under graph minors."
  [arXiv:2510.19285](https://arxiv.org/abs/2510.19285)
* [Pi26] Pitz, M. (2026). "On well-quasi-ordering, self-minors and the number of minor types of
  countable graphs." [arXiv:2612.37394](https://arxiv.org/abs/2612.37394)
-/

@[expose] public section

open SimpleGraph

namespace SeymourSelfMinorConjecture

variable {V W : Type*}

/-- `B` is a model of `H` in `G`. It assigns to every vertex of `H` a nonempty connected set of
vertices of `G`, its branch set. The branch sets are pairwise disjoint, and `G` has an edge
between the branch sets of any two adjacent vertices of `H`. Branch sets may be infinite. -/
structure IsMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop where
  connected : ∀ w, (G.induce (B w)).Connected
  disjoint : Pairwise fun u v => Disjoint (B u) (B v)
  adj : ∀ ⦃u v⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y

/-- `H` is a minor of `G`. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- `G` is a proper minor of itself: it has a model in itself that does not arise from an
automorphism of `G`. Thus the model deletes or contracts at least one edge, or deletes at least
one vertex. This is the definition of [Pi26]. -/
def IsProperSelfMinor (G : SimpleGraph V) : Prop :=
  ∃ B : V → Set V, IsMinorModel G G B ∧ ∀ φ : G ≃g G, B ≠ fun v => {φ v}

/--
**Seymour's self-minor conjecture**, countable case. Every countably infinite graph is a proper
minor of itself.

The original conjecture had no restriction on the cardinality. It fails for some uncountable
graphs [Op90].
-/
@[category research open, AMS 5]
theorem seymour_self_minor_conjecture (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V) :
    IsProperSelfMinor G := by
  sorry

/--
**Thomas's conjecture** [Th89]. The countable graphs are well-quasi-ordered by the minor relation:
in every sequence $G_0, G_1, \dots$ of countable graphs, some $G_i$ is a minor of some $G_j$ with
$i < j$. This is equivalent to `seymour_self_minor_conjecture` [Pi26].
-/
@[category research open, AMS 5]
theorem seymour_self_minor_conjecture.variants.thomas (V : ℕ → Type) [∀ i, Countable (V i)]
    (G : ∀ i, SimpleGraph (V i)) : ∃ i j, i < j ∧ IsMinor (G i) (G j) := by
  sorry

/-- An injective homomorphism gives a model whose branch sets are singletons. -/
@[category API, AMS 5]
theorem isMinorModel_singleton {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    (hf : Function.Injective f) : IsMinorModel H G fun w => {f w} where
  connected w := by
    have : Subsingleton ({f w} : Set V) := inferInstance
    have : Nonempty ({f w} : Set V) := inferInstance
    exact Connected.of_subsingleton
  disjoint u v huv := by simpa using hf.ne huv
  adj u v huv := ⟨f u, rfl, f v, rfl, f.map_adj huv⟩

/-- Every graph is a minor of itself. -/
@[category test, AMS 5]
theorem isMinor_refl (G : SimpleGraph V) : IsMinor G G :=
  ⟨_, isMinorModel_singleton Hom.id Function.injective_id⟩

/-- An infinite graph with no edges is a proper minor of itself: delete one vertex. -/
@[category test, AMS 5]
theorem isProperSelfMinor_bot [Infinite V] : IsProperSelfMinor (⊥ : SimpleGraph V) := by
  obtain ⟨f, hf, hs⟩ : ∃ f : V → V, Function.Injective f ∧ ¬ Function.Surjective f := by
    obtain ⟨x⟩ : Nonempty V := inferInstance
    obtain ⟨e⟩ : Nonempty (V ≃ ({x}ᶜ : Set V)) := Cardinal.eq.mp
      (Cardinal.mk_compl_of_infinite {x} <| by
        rw [Cardinal.mk_singleton]
        exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk V)).symm
    exact ⟨fun v => e v, Subtype.val_injective.comp e.injective, fun h =>
      let ⟨v, hv⟩ := h x
      (e v).2 hv⟩
  refine ⟨_, isMinorModel_singleton ⟨f, fun h => ((bot_adj _ _).mp h).elim⟩ hf,
    fun φ h => hs fun y => ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective y
  exact ⟨x, Set.singleton_injective (congrFun h x)⟩

/-- A finite graph is never a proper minor of itself, so the conjecture needs `Infinite V`. -/
@[category test, AMS 5]
theorem not_isProperSelfMinor_of_finite [Finite V] (G : SimpleGraph V) :
    ¬ IsProperSelfMinor G := by
  classical
  have := Fintype.ofFinite V
  rintro ⟨B, hB, hφ⟩
  have hne : ∀ v, (B v).Nonempty := fun v => Set.nonempty_coe_sort.mp (hB.connected v).nonempty
  choose f hf using hne
  have hinj : Function.Injective f := fun u v huv => by
    by_contra h
    exact Set.disjoint_left.mp (hB.disjoint h) (hf u) (huv ▸ hf v)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  have hB' : ∀ v, B v = {f v} := fun v => by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hf v, fun x hx => ?_⟩
    obtain ⟨u, rfl⟩ := hsurj x
    by_contra h
    exact Set.disjoint_left.mp (hB.disjoint fun e => h (congrArg f e)) (hf u) hx
  have hadj : ∀ u v, G.Adj u v → G.Adj (f u) (f v) := fun u v huv => by
    obtain ⟨x, hx, y, hy, h⟩ := hB.adj huv
    rw [hB', Set.mem_singleton_iff] at hx hy
    exact hx ▸ hy ▸ h
  let F : G →g G := ⟨f, fun {u v} h => hadj u v h⟩
  have hiff : ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v := by
    have hmap : Function.Surjective F.mapEdgeSet :=
      Finite.surjective_of_injective (Hom.mapEdgeSet.injective F hinj)
    refine fun u v => ⟨fun h => ?_, hadj u v⟩
    obtain ⟨⟨e, he⟩, h'⟩ := hmap ⟨s(f u, f v), h⟩
    have h2 : Sym2.map f e = Sym2.map f s(u, v) := congrArg Subtype.val h'
    rw [Sym2.map.injective hinj h2] at he
    exact he
  exact hφ ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {u v} => hiff u v⟩ (funext hB')

end SeymourSelfMinorConjecture
