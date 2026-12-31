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

public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Sectional rank

`Group.sectionalRank G` is the sectional rank of a finite group `G`: the largest number of
generators needed by a section `H ⧸ N` of `G`, where `H` is a subgroup of `G` and `N` is a normal
subgroup of `H`. A quotient of `H` needs at most as many generators as `H`, so we define it as a
maximum over the subgroups of `G`. `Group.sectionalRank_le_iff_forall_quotient` shows that this
agrees with the definition by sections. For finite groups it is also called the Prüfer rank.

Some authors use only the elementary abelian sections of `G`. For finite `p`-groups this gives the
same number, but not for all finite groups: for the symmetric group on three letters it gives `1`,
while `Group.sectionalRank` is `2`.
-/

namespace Group

variable {G : Type*} [Group G] [Finite G]

variable (G) in
/-- The sectional rank of a finite group `G`: the maximum over all subgroups `H` of `G` of the
minimum number of generators of `H`. -/
noncomputable def sectionalRank : ℕ := ⨆ H : Subgroup G, rank H

theorem sectionalRank_le_iff {n : ℕ} : sectionalRank G ≤ n ↔ ∀ H : Subgroup G, rank H ≤ n :=
  ciSup_le_iff (Set.finite_range _).bddAbove

theorem rank_subgroup_le_sectionalRank (H : Subgroup G) : rank H ≤ sectionalRank G :=
  sectionalRank_le_iff.1 le_rfl H

variable (G) in
theorem rank_le_sectionalRank : rank G ≤ sectionalRank G :=
  (rank_congr Subgroup.topEquiv).symm.trans_le (rank_subgroup_le_sectionalRank ⊤)

/-- The sectional rank is the maximum of the number of generators over all sections `H ⧸ N`. -/
theorem sectionalRank_le_iff_forall_quotient {n : ℕ} :
    sectionalRank G ≤ n ↔ ∀ (H : Subgroup G) (N : Subgroup H) [N.Normal], rank (H ⧸ N) ≤ n := by
  refine sectionalRank_le_iff.trans ⟨fun h H N _ ↦ ?_, fun h H ↦ ?_⟩
  · exact (rank_le_of_surjective _ (QuotientGroup.mk'_surjective N)).trans (h H)
  · exact (rank_congr QuotientGroup.quotientBot).symm.trans_le (h H ⊥)

theorem sectionalRank_le_of_injective {G' : Type*} [Group G'] [Finite G'] (f : G →* G')
    (hf : Function.Injective f) : sectionalRank G ≤ sectionalRank G' :=
  sectionalRank_le_iff.2 fun H ↦ (rank_congr (H.equivMapOfInjective f hf)).trans_le
    (rank_subgroup_le_sectionalRank _)

theorem sectionalRank_subgroup_le (H : Subgroup G) : sectionalRank H ≤ sectionalRank G :=
  sectionalRank_le_of_injective H.subtype H.subtype_injective

theorem sectionalRank_eq_zero_iff : sectionalRank G = 0 ↔ Subsingleton G := by
  refine ⟨fun h ↦ rank_eq_zero_iff.1 (Nat.le_zero.1 (h ▸ rank_le_sectionalRank G)), fun _ ↦ ?_⟩
  exact Nat.le_zero.1 (sectionalRank_le_iff.2 fun H ↦ (rank_eq_zero H).le)

/-- A finite group has sectional rank at most `1` if and only if it is cyclic. -/
theorem sectionalRank_le_one_iff : sectionalRank G ≤ 1 ↔ IsCyclic G := by
  have key (K : Type _) [Group K] [Finite K] : rank K ≤ 1 ↔ IsCyclic K := by
    refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨S, hS, hS'⟩ := rank_spec K
      obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.1 (hS.trans_le h)
      refine ⟨x, fun y ↦ ?_⟩
      change y ∈ Subgroup.zpowers x
      rw [Subgroup.zpowers_eq_closure]
      exact Subgroup.closure_mono (by exact_mod_cast hx) (hS' ▸ Subgroup.mem_top y)
    · obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := K)
      refine (rank_le (S := {x}) ?_).trans_eq (Finset.card_singleton x)
      rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]
      exact (Subgroup.eq_top_iff' _).2 hx
  refine ⟨fun h ↦ (key G).1 ((rank_le_sectionalRank G).trans h), fun _ ↦ ?_⟩
  exact sectionalRank_le_iff.2 fun H ↦ (key H).2 inferInstance

end Group
