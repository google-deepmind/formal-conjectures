/-
Copyright 2027 The Formal Conjectures Authors.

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

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Puncturing downward covers

Identify a binary word with its support. Fixing some coordinates to one and
then deleting them preserves the covering radius. Counting over all choices
of coordinates gives the second inequality in Theorem 1 of
[P. Gaur, Formal weight-profile bounds and small binary asymmetric covering codes](https://github.com/pragyaangaur/discrete-geometry/blob/df24597384c5a9907beaff6f8a0f1f95416c1658/finite-geometry/manuscripts/asymmetric-cover-profiles/paper.pdf)
for arbitrary radius. The radius-two case is used in Proposition 1 of
[D. Anikait, A hybrid verification of $D(8,2)=23$ for radius-two binary asymmetric covering codes](https://github.com/pragyaangaur/discrete-geometry/blob/748a417258f51a0aa277b40270f67b12c62f2866/finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight/paper.pdf).
-/

@[expose] public section

namespace Finset

variable {α : Type*} [DecidableEq α] {s t : Finset α} {C : Finset (Finset α)} {r : ℕ}

/-- Every subset of `s` can be obtained by removing at most `r` elements from
a member of `C`, and all members of `C` lie in `s`. -/
def IsDownwardCover (s : Finset α) (C : Finset (Finset α)) (r : ℕ) : Prop :=
  (∀ c ∈ C, c ⊆ s) ∧ ∀ x ⊆ s, ∃ c ∈ C, x ⊆ c ∧ #(c \ x) ≤ r

/-- Restricting to words containing `t` and deleting `t` preserves coverage. -/
theorem IsDownwardCover.puncture (h : IsDownwardCover s C r) (ht : t ⊆ s) :
    IsDownwardCover (s \ t) ((C.filter (t ⊆ ·)).image (· \ t)) r := by
  constructor
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
    exact sdiff_subset_sdiff (h.1 c (mem_filter.mp hc).1) (Subset.refl _)
  intro x hx
  obtain ⟨c, hc, hxc, hr⟩ := h.2 (x ∪ t) (union_subset (hx.trans sdiff_subset) ht)
  refine ⟨c \ t, mem_image_of_mem _ (mem_filter.mpr ⟨hc, subset_union_right.trans hxc⟩), ?_, ?_⟩
  · exact fun a ha => mem_sdiff.mpr ⟨hxc (mem_union_left _ ha), (mem_sdiff.mp (hx ha)).2⟩
  refine (card_le_card ?_).trans hr
  intro a ha
  simp only [mem_sdiff, mem_union] at ha ⊢
  exact ⟨ha.1.1, fun h' => h'.elim ha.2 ha.1.2⟩

/-- If every cover after deleting `j` coordinates needs at least `d` words,
counting the pairs of a word and a contained `j`-set gives a weight bound. -/
theorem IsDownwardCover.puncture_bound (h : IsDownwardCover s C r) {j d : ℕ}
    (hd : ∀ t ∈ s.powersetCard j, ∀ D, IsDownwardCover (s \ t) D r → d ≤ #D) :
    (#s).choose j * d ≤ ∑ c ∈ C, (#c).choose j := by
  calc
    _ = ∑ _ ∈ s.powersetCard j, d := by simp [card_powersetCard]
    _ ≤ ∑ t ∈ s.powersetCard j, ∑ c ∈ C, if t ⊆ c then 1 else 0 := by
      refine sum_le_sum fun t ht => ?_
      rw [← sum_filter]
      simp
      exact (hd t ht _ (h.puncture (mem_powersetCard.mp ht).1)).trans card_image_le
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun c hc => ?_
      have eq : (s.powersetCard j).filter (· ⊆ c) = c.powersetCard j := by
        ext t
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨a.1.trans (h.1 c hc), a.2⟩, a.1⟩⟩
      rw [← sum_filter, eq]
      simp [card_powersetCard]

end Finset
