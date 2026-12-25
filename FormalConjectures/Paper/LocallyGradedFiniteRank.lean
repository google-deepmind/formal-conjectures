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
# Locally graded groups of finite rank

Kourovka Notebook Problem 18.37 asks whether every locally graded group of finite rank is
almost locally soluble. A group is locally graded if every nontrivial finitely generated
subgroup has a nontrivial finite quotient. It has finite Prüfer rank if there is a bound on
the number of generators of its finitely generated subgroups. It is almost locally soluble if
it has a locally soluble subgroup of finite index.

Černikov proved that every group of finite rank in his class $\mathfrak{X}$ is almost locally
soluble. That class is contained in the class of locally graded groups and contains the
residually finite groups and the periodic locally graded groups. Lubotzky and Mann had
already proved the residually finite case. Whether every locally graded group of finite rank
is almost locally soluble remains open.

*References:*
- [Kou] E. I. Khukhro and V. D. Mazurov, eds., *The Kourovka Notebook*, 21st ed., 2026.
  arXiv:1401.0300v52. Problem 18.37.
- [Čer90] N. S. Černikov, *Theorem on groups of finite special rank*, Ukrainian Math. J.
  **42** (1990), 855–861.
- [LM89] A. Lubotzky and A. Mann, *Residually finite groups of finite rank*,
  Math. Proc. Cambridge Philos. Soc. **106** (1989), 385–388.
- [Dix08] M. R. Dixon, *Certain rank conditions on groups*, Note Mat. **28** (2008),
  suppl. 2, 151–175.
-/

@[expose] public section

namespace LocallyGradedFiniteRank

/--
A group is locally graded if every nontrivial finitely generated subgroup has a nontrivial
finite quotient.
-/
def IsLocallyGraded (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ →
    ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ N ≠ ⊤

/--
A group has finite Prüfer rank if some natural number bounds the number of generators of
every finitely generated subgroup.
-/
def HasFiniteRank (G : Type*) [Group G] : Prop :=
  ∃ r : ℕ, ∀ H : Subgroup G, H.FG →
    ∃ S : Finset G, S.card ≤ r ∧ Subgroup.closure (S : Set G) = H

/-- A group is locally soluble if every finitely generated subgroup is soluble. -/
def IsLocallySoluble (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsSolvable H

/-- A group is almost locally soluble if it has a locally soluble subgroup of finite index. -/
def IsAlmostLocallySoluble (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsLocallySoluble H

/-- Every finite group is locally graded. -/
@[category test, AMS 20]
theorem isLocallyGraded_of_finite (G : Type*) [Group G] [Finite G] : IsLocallyGraded G := by
  intro H _ hne
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hne
  exact ⟨⊥, inferInstance, inferInstance, bot_ne_top⟩

/-- Every finite group has finite Prüfer rank. -/
@[category test, AMS 20]
theorem hasFiniteRank_of_finite (G : Type*) [Group G] [Finite G] : HasFiniteRank G := by
  classical
  refine ⟨Nat.card G, fun H _ => ?_⟩
  let _ : Fintype H := Fintype.ofFinite H
  refine ⟨Finset.univ.image (Subtype.val : H → G), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_le_card_group H
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Subtype.range_coe, Subgroup.closure_eq]

/-- Every soluble group is locally soluble. -/
@[category test, AMS 20]
theorem isLocallySoluble_of_solvable (G : Type*) [Group G] [Group.IsSolvable G] :
    IsLocallySoluble G :=
  fun _ _ => inferInstance

/-- Every commutative group is almost locally soluble. -/
@[category test, AMS 20]
theorem isAlmostLocallySoluble_of_commGroup (G : Type*) [CommGroup G] :
    IsAlmostLocallySoluble G :=
  ⟨⊤, inferInstance, fun _ _ => inferInstance⟩

/-- The trivial group is locally graded, since it has no nontrivial subgroup. -/
@[category test, AMS 20]
theorem isLocallyGraded_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsLocallyGraded G := by
  intro H _ hne
  exact (hne (Subsingleton.elim H ⊥)).elim

/--
Kourovka Notebook Problem 18.37. Is every locally graded group of finite rank almost locally
soluble?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_37 :
    ∀ (G : Type) (_ : Group G), IsLocallyGraded G → HasFiniteRank G →
      IsAlmostLocallySoluble G := by
  sorry

end LocallyGradedFiniteRank
