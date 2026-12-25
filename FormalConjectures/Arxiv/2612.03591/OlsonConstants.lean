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
# Zero-sum free subset sums and Olson constants

A finite subset $A$ of an abelian group is *zero-sum free* if no nonempty subset of $A$ sums to
zero. The Olson constant $\mathrm{Ol}(G)$ of a finite abelian group $G$ is the least $k$ such that
every $k$-element subset of $G$ contains a nonempty zero-sum subset.

Erdős conjectured that every subset of a finite abelian group $G$ with at least $\sqrt{2|G|}$
elements contains a nonempty zero-sum subset. Subocz conjectured in 2000 that cyclic groups
maximize the Olson constant among finite abelian groups of the same order. Han, Liu and Zhong prove
both statements for all sufficiently large orders, and determine $\mathrm{Ol}(C_n)$ exactly for all
sufficiently large $n$. They also show that, for large $n$ in the exceptional set $\mathcal{E}$,
noncyclic groups of order $n$ have strictly smaller Olson constant than the cyclic group. Both
conjectures remain open for general orders.

*Reference:* [arxiv/2612.03591](https://arxiv.org/abs/2612.03591)
**Zero-Sum Free Subset Sums and Olson Constants**
by *Dongchun Han, Chao Liu and Qinghai Zhong*
-/

@[expose] public section

namespace Arxiv.«2612.03591»

/-- A finite subset `A` of an abelian group is zero-sum free if no nonempty subset of `A` has
sum zero. -/
def IsZeroSumFree {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∑ x ∈ S, x ≠ 0

instance {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    Decidable (IsZeroSumFree A) :=
  decidable_of_iff (∀ S ∈ A.powerset, S.Nonempty → ∑ x ∈ S, x ≠ 0) (by simp [IsZeroSumFree])

/-- The Olson constant of an abelian group `G`: the least `k` such that every `k`-element subset
of `G` contains a nonempty zero-sum subset. -/
noncomputable def olsonConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {k : ℕ | ∀ A : Finset G, A.card = k → ¬ IsZeroSumFree A}

/-- The empty subset is vacuously zero-sum free. -/
@[category API, AMS 5 11]
theorem isZeroSumFree_empty {G : Type*} [AddCommGroup G] :
    IsZeroSumFree (∅ : Finset G) := by
  intro S hS hne
  exact (hne.ne_empty (Finset.subset_empty.mp hS)).elim

/-- Any subset containing `0` is not zero-sum free. -/
@[category API, AMS 5 11]
theorem not_isZeroSumFree_of_zero_mem {G : Type*} [AddCommGroup G] {A : Finset G} (h0 : 0 ∈ A) :
    ¬ IsZeroSumFree A := fun h =>
  h {0} (Finset.singleton_subset_iff.mpr h0) (Finset.singleton_nonempty 0) (by simp)

/-- For every finite abelian group `G`, the Olson constant is at most $|G|$ (the whole group
contains `0`). In particular, the defining set of `olsonConstant G` is nonempty. -/
@[category API, AMS 5 11 20]
theorem olsonConstant_le_card (G : Type*) [AddCommGroup G] [Fintype G] :
    olsonConstant G ≤ Fintype.card G :=
  Nat.sInf_le fun A hA =>
    not_isZeroSumFree_of_zero_mem (by rw [Finset.eq_univ_of_card A hA]; exact Finset.mem_univ 0)

/-- Any zero-sum free subset `A` gives a strict lower bound `A.card < olsonConstant G`. -/
@[category API, AMS 5 11 20]
theorem lt_olsonConstant_of_isZeroSumFree {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : IsZeroSumFree A) : A.card < olsonConstant G := by
  by_contra hle
  rw [not_lt] at hle
  have hne : {k : ℕ | ∀ B : Finset G, B.card = k → ¬ IsZeroSumFree B}.Nonempty :=
    ⟨Fintype.card G, fun B hB =>
      not_isZeroSumFree_of_zero_mem (by rw [Finset.eq_univ_of_card B hB]; exact Finset.mem_univ 0)⟩
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hle
  exact Nat.sInf_mem hne B hBcard fun S hS hSne => hA S (hS.trans hBA) hSne

/-- For every finite abelian group `G`, the Olson constant is positive. -/
@[category API, AMS 5 11 20]
theorem olsonConstant_pos (G : Type*) [AddCommGroup G] [Fintype G] :
    0 < olsonConstant G := by
  simpa using lt_olsonConstant_of_isZeroSumFree (isZeroSumFree_empty (G := G))

/-- The trivial group has Olson constant `1`. -/
@[category test, AMS 5 11 20]
theorem olsonConstant_zmod_one : olsonConstant (ZMod 1) = 1 := by
  have h1 := olsonConstant_pos (ZMod 1)
  have h2 := olsonConstant_le_card (ZMod 1)
  simp at h2
  omega

/-- The cyclic group of order `2` has Olson constant `2`. -/
@[category test, AMS 5 11 20]
theorem olsonConstant_zmod_two : olsonConstant (ZMod 2) = 2 := by
  have hle := olsonConstant_le_card (ZMod 2)
  simp at hle
  have hlt : ({(1 : ZMod 2)} : Finset (ZMod 2)).card < olsonConstant (ZMod 2) :=
    lt_olsonConstant_of_isZeroSumFree (by decide)
  have hcard : ({(1 : ZMod 2)} : Finset (ZMod 2)).card = 1 := by decide
  omega

/-- The cyclic group of order `4` has Olson constant `3`. -/
@[category test, AMS 5 11 20]
theorem olsonConstant_zmod_four : olsonConstant (ZMod 4) = 3 := by
  have hlt : ({(1 : ZMod 4), 2} : Finset (ZMod 4)).card < olsonConstant (ZMod 4) :=
    lt_olsonConstant_of_isZeroSumFree (by decide)
  have hcard : ({(1 : ZMod 4), 2} : Finset (ZMod 4)).card = 2 := by decide
  have hle : olsonConstant (ZMod 4) ≤ 3 := by
    refine Nat.sInf_le fun A hA => ?_
    by_cases h0 : (0 : ZMod 4) ∈ A
    · exact not_isZeroSumFree_of_zero_mem h0
    · have heq : A = Finset.univ.erase (0 : ZMod 4) :=
        Finset.eq_of_subset_of_card_le
          (Finset.subset_erase.mpr ⟨Finset.subset_univ A, h0⟩) (by rw [hA]; decide)
      intro hfree
      exact hfree {1, 3} (by rw [heq]; decide) (by decide) (by decide)
  omega

/-- The Klein four-group `ZMod 2 × ZMod 2` also has Olson constant `3`, matching `ZMod 4`. -/
@[category test, AMS 5 11 20]
theorem olsonConstant_zmod_two_prod : olsonConstant (ZMod 2 × ZMod 2) = 3 := by
  have hlt : ({((1 : ZMod 2), (0 : ZMod 2)), (0, 1)} : Finset (ZMod 2 × ZMod 2)).card <
      olsonConstant (ZMod 2 × ZMod 2) :=
    lt_olsonConstant_of_isZeroSumFree (by decide)
  have hcard : ({((1 : ZMod 2), (0 : ZMod 2)), (0, 1)} : Finset (ZMod 2 × ZMod 2)).card = 2 := by
    decide
  have hle : olsonConstant (ZMod 2 × ZMod 2) ≤ 3 := by
    refine Nat.sInf_le fun A hA => ?_
    by_cases h0 : ((0 : ZMod 2), (0 : ZMod 2)) ∈ A
    · exact not_isZeroSumFree_of_zero_mem h0
    · have heq : A = Finset.univ.erase ((0 : ZMod 2), (0 : ZMod 2)) :=
        Finset.eq_of_subset_of_card_le
          (Finset.subset_erase.mpr ⟨Finset.subset_univ A, h0⟩) (by rw [hA]; decide)
      intro hfree
      exact hfree A Finset.Subset.rfl (Finset.card_pos.mp (by omega)) (by rw [heq]; decide)
  omega

/--
Erdős conjectured that every subset of a finite abelian group $G$ with at least $\sqrt{2|G|}$
elements contains a nonempty zero-sum subset.
-/
@[category research open, AMS 5 11]
theorem erdos_olson_threshold :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A := by
  sorry

/--
Subocz's conjecture: among finite abelian groups of the same order, the cyclic group has the
largest Olson constant.
-/
@[category research open, AMS 5 11 20]
theorem subocz_conjecture :
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  sorry

end Arxiv.«2612.03591»
