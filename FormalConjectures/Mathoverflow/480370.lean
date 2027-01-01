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
public import FormalConjectures.Wikipedia.UnionClosed

/-!
# Mathoverflow 480370

Consider a union-closed family $\mathcal{F}$ of more than one finite set. It is conjectured that
there exist $A, B \in \mathcal{F}$ such that $A \setminus B$ is nonempty and is contained in at
least half of the members of $\mathcal{F}$. This implies the union-closed sets conjecture.
The question asks whether there is a counterexample and, otherwise, whether the union-closed
sets conjecture implies this stronger statement.

*References:*
- [mathoverflow/480370](https://mathoverflow.net/questions/480370), asked by user
  [*Fabius Wiesner*](https://mathoverflow.net/users/136218/fabius-wiesner).
-/

@[expose] public section

namespace Mathoverflow480370

/-- The proposed strengthening: every finite union-closed family with more than one member
contains sets $A$ and $B$ such that $A \setminus B$ is a nonempty subset of at least half of
the members of the family. -/
def StrongConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    1 < F.card → UnionClosed.IsUnionClosed F →
      ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
        F.card ≤ 2 * (F.filter fun C => A \ B ⊆ C).card

/-- The union-closed sets conjecture, stated for families of finite sets. -/
def UnionClosedConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    UnionClosed.IsUnionClosed F → (∃ A ∈ F, A.Nonempty) →
      ∃ x : α, F.card ≤ 2 * (F.filter fun C => x ∈ C).card

/-- Is there a counterexample to the proposed strengthening of the union-closed sets
conjecture? -/
@[category research open, question, AMS 5]
theorem mathoverflow_480370 : ¬ StrongConjecture := by
  sorry

/-- Does the union-closed sets conjecture imply the proposed strengthening?

Yes: the members of $\mathcal{F}$ with a least strict superset separate $\mathcal{F}$, giving a
union-closed family of the same size; applying the conjecture yields such a $B$ with least strict
superset $A$, so $A \setminus B \subseteq C$ whenever $C \in \mathcal{F}$ and $C \nsubseteq B$. -/
@[category research solved, question, AMS 5]
theorem mathoverflow_480370.variants.implied :
    UnionClosedConjecture → StrongConjecture := by
  intro hUCC α _ F hcard hUC
  let M := F.filter fun B => ∃ A ∈ F, B ⊂ A ∧ ∀ D ∈ F, B ⊂ D → A ⊆ D
  let φ : Finset α → Finset (Finset α) := fun C => M.filter fun B => ¬ C ⊆ B
  have hss : ∀ {B X : Finset α}, ¬ X ⊆ B → B ⊂ B ∪ X := fun hXB =>
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_union_left, fun h => hXB (h ▸ Finset.subset_union_right)⟩
  have hsep : ∀ {X Y}, X ∈ F → Y ∈ F → ¬ X ⊆ Y → φ X ≠ φ Y := by
    intro X Y hX hY hXY heq
    obtain ⟨B, hBT, hmax⟩ := Finset.exists_max_image (F.filter fun D => Y ⊆ D ∧ ¬ X ⊆ D)
      Finset.card ⟨Y, Finset.mem_filter.mpr ⟨hY, Finset.Subset.rfl, hXY⟩⟩
    obtain ⟨hBF, hYB, hXB⟩ := Finset.mem_filter.mp hBT
    have hBM : B ∈ M := Finset.mem_filter.mpr ⟨hBF, B ∪ X, hUC B hBF X hX, hss hXB,
      fun D hDF hBD => Finset.union_subset hBD.subset (by_contra fun hXD =>
        not_lt_of_ge (hmax D (Finset.mem_filter.mpr ⟨hDF, hYB.trans hBD.subset, hXD⟩))
          (Finset.card_lt_card hBD))⟩
    have h := (Finset.ext_iff.mp heq B).mp (Finset.mem_filter.mpr ⟨hBM, hXB⟩)
    exact (Finset.mem_filter.mp h).2 hYB
  have hF'card : (F.image φ).card = F.card := Finset.card_image_of_injOn fun X hX Y hY heq =>
    Finset.Subset.antisymm (by_contra fun h => hsep hX hY h heq)
      (by_contra fun h => hsep hY hX h heq.symm)
  have hF'UC : UnionClosed.IsUnionClosed (F.image φ) := by
    intro _ h1 _ h2
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp h2
    refine Finset.mem_image.mpr ⟨X ∪ Y, hUC X hX Y hY, ?_⟩
    ext B; simp only [φ, Finset.mem_filter, Finset.mem_union, Finset.union_subset_iff]; tauto
  have hF'ne : ∃ S ∈ F.image φ, S.Nonempty := by
    obtain ⟨S, hS, T, hT, hST⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.image φ).card)
    exact if h : S = ∅ then ⟨T, hT, Finset.nonempty_iff_ne_empty.mpr (h ▸ hST.symm)⟩
      else ⟨S, hS, Finset.nonempty_iff_ne_empty.mpr h⟩
  obtain ⟨B, hB⟩ := hUCC (Finset α) (F.image φ) hF'UC hF'ne
  obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < ((F.image φ).filter fun S => B ∈ S).card)
  obtain ⟨⟨_, _, rfl⟩, hBS⟩ := (Finset.mem_filter.mp hS).imp_left Finset.mem_image.mp
  obtain ⟨hBF, A, hAF, hBA, hAmin⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hBS).1
  refine ⟨A, hAF, B, hBF,
    Finset.sdiff_nonempty.mpr (fun h => hBA.ne (Finset.Subset.antisymm hBA.subset h)), ?_⟩
  have hsub : (F.image φ).filter (fun S => B ∈ S) ⊆ (F.filter fun C => A \ B ⊆ C).image φ := by
    intro _ hS'
    obtain ⟨⟨C, hCF, rfl⟩, hBS'⟩ := (Finset.mem_filter.mp hS').imp_left Finset.mem_image.mp
    have hA := hAmin (B ∪ C) (hUC B hBF C hCF) (hss (Finset.mem_filter.mp hBS').2)
    exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCF, fun x hx =>
      (Finset.mem_union.mp (hA (Finset.mem_sdiff.mp hx).1)).resolve_left
        (Finset.mem_sdiff.mp hx).2⟩, rfl⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le; omega

end Mathoverflow480370
