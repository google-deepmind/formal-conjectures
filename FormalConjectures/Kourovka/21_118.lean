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
# Problem 21.118

by E. Schesler

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.118.

The problem is attributed to A. Thom.
-/

@[expose] public section

namespace Kourovka.«21.118»

/--
(A. Thom). Is there any group which is not isomorphic to the quotient of a residually finite
group by an amenable normal subgroup?

The answer is affirmative. The [affirmative solution](https://nilradical.ai/notes/kourovka-21-118/)
constructs a group for which every residually finite cover has a kernel containing a free group of
rank two, so the kernel cannot be amenable. The question as printed allows this uncountable
witness.
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_118 :
    ∃ (G : Type) (_ : Group G), ∀ (Γ : Type) (_ : Group Γ), Group.ResiduallyFinite Γ →
      ∀ N : Subgroup Γ, ∀ (_ : N.Normal), IsAmenable N → ¬ Nonempty (G ≃* Γ ⧸ N) := by
  sorry

/-- Every subsingleton group is amenable, via the measure that assigns $1$ to every nonempty
subset. -/
@[category test, AMS 20]
theorem isAmenableGroup_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsAmenable G := by
  classical
  refine ⟨fun s => if s.Nonempty then 1 else 0, ⟨?_, fun s => ?_, fun s t hst => ?_⟩,
    fun g s => ?_⟩
  · simp [Set.univ_nonempty]
  · dsimp only
    split_ifs <;> norm_num
  · dsimp only
    by_cases hs : s.Nonempty
    · have ht : ¬ t.Nonempty := by
        rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := hs
        exact Set.disjoint_left.mp hst hy (Subsingleton.elim y x ▸ hx)
      have hst' : (s ∪ t).Nonempty := hs.mono Set.subset_union_left
      simp [hs, ht, hst']
    · by_cases ht : t.Nonempty
      · have hst' : (s ∪ t).Nonempty := ht.mono Set.subset_union_right
        simp [hs, ht, hst']
      · have hst' : ¬ (s ∪ t).Nonempty := by
          rintro ⟨x, hx⟩
          rcases hx with hx | hx
          · exact hs ⟨x, hx⟩
          · exact ht ⟨x, hx⟩
        simp [hs, ht, hst']
  · have himg : ((fun x => g * x) '' s).Nonempty ↔ s.Nonempty := Set.image_nonempty
    have hsmul : ((fun x => g • x) '' s).Nonempty ↔ s.Nonempty := Set.image_nonempty
    simp only [hsmul]

/-- The trivial subgroup is amenable. -/
@[category test, AMS 20]
theorem isAmenableGroup_bot (G : Type*) [Group G] : IsAmenable (⊥ : Subgroup G) :=
  isAmenableGroup_of_subsingleton _

/-- The quotient of a group by its trivial normal subgroup is isomorphic to the group itself. -/
@[category test, AMS 20]
theorem quotient_bot_mulEquiv (G : Type*) [Group G] : Nonempty (G ≃* G ⧸ (⊥ : Subgroup G)) :=
  ⟨QuotientGroup.quotientBot.symm⟩

end Kourovka.«21.118»
