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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination

/-!
# A degree-sensitive upper bound for k-domination

Choose a maximum cut of the vertices of degree at least 2k − 1. Keep the
smaller side and all low-degree vertices. Moving a single vertex cannot
improve the cut, so every excluded vertex has at least k retained neighbors.

The minimum-degree corollary is the classical half-order bound for k-domination.
-/

@[expose] public section

namespace SimpleGraph
open Finset
universe u
variable {α : Type u} (G : SimpleGraph α) [DecidableRel G.Adj]
private def degTo (A : Finset α) (v : α) : ℕ := (A.filter (G.Adj v)).card

private def cut (A B : Finset α) : ℕ := ∑ v ∈ A, degTo G B v

private lemma cut_symm (A B : Finset α) : cut G A B = cut G B A := by
  unfold cut degTo
  simp only [card_filter]
  rw [sum_comm]
  simp_rw [G.adj_comm]

variable [DecidableEq α]

private lemma cut_insert (A B : Finset α) {v : α} (hv : v ∉ A) :
    cut G (insert v A) B = degTo G B v + cut G A B :=
  Finset.sum_insert hv

private lemma cut_local {R A : Finset α} (hA : A ⊆ R)
    (h : ∀ C ⊆ R, cut G C (R \ C) ≤ cut G A (R \ A)) {v : α} (hv : v ∈ A) :
    degTo G A v ≤ degTo G (R \ A) v := by
  have h' := h (A.erase v) ((erase_subset v A).trans hA)
  have e : R \ A.erase v = insert v (R \ A) := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_erase]
    by_cases hx : x = v
    · subst x
      simp [hA hv]
    · simp [hx]
  have hdeg : degTo G (A.erase v) v = degTo G A v := by
    unfold degTo
    rw [filter_erase, erase_eq_of_notMem (by simp)]
  have eA : cut G A (R \ A) = degTo G (R \ A) v + cut G (A.erase v) (R \ A) := by
    simpa only [insert_erase hv] using cut_insert G (A.erase v) (R \ A) (notMem_erase v A)
  rw [eA, e, cut_symm G (A.erase v), cut_insert G _ _ (by simp [hv]),
    hdeg, cut_symm G (R \ A)] at h'
  omega

/-- A maximum cut of a vertex set has a side of size at least half in which
each vertex has at least as many neighbors across the cut as on its own side. -/
private lemma large_side (R : Finset α) :
    ∃ A ⊆ R, R.card ≤ 2 * A.card ∧ ∀ v ∈ A, degTo G A v ≤ degTo G (R \ A) v := by
  obtain ⟨A, hA, h⟩ := exists_max_image R.powerset (fun C => cut G C (R \ C))
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  simp only [mem_powerset] at hA h
  by_cases hsize : R.card ≤ 2 * A.card
  · exact ⟨A, hA, hsize, fun _ => cut_local G hA h⟩
  · refine ⟨R \ A, sdiff_subset, ?_, fun _ => cut_local G sdiff_subset ?_⟩
    · have := card_sdiff_add_card_eq_card hA
      omega
    · rw [Finset.sdiff_sdiff_eq_self hA, cut_symm G (R \ A)]
      exact h

private lemma degTo_add {A B : Finset α} (hd : Disjoint A B) (v : α) :
    degTo G (A ∪ B) v = degTo G A v + degTo G B v := by
  unfold degTo
  rw [filter_union, card_union_of_disjoint]
  exact hd.mono (filter_subset _ _) (filter_subset _ _)

omit [DecidableEq α] in
private lemma degTo_mono {A B : Finset α} (h : A ⊆ B) (v : α) :
    degTo G A v ≤ degTo G B v :=
  card_le_card (filter_subset_filter _ h)

variable [Fintype α]

omit [DecidableEq α] in
private lemma degTo_univ (v : α) : degTo G univ v = G.degree v := by
  rw [SimpleGraph.degree, neighborFinset_eq_filter]
  rfl

private lemma degTo_compl (A : Finset α) (v : α) :
    degTo G A v + degTo G Aᶜ v = G.degree v := by
  rw [← degTo_add G disjoint_compl_right, sup_eq_union.symm, sup_compl_eq_top]
  exact degTo_univ G v

/-- At least half the vertices of degree at least `2 * k - 1` can be
simultaneously left out of a k-dominating set. -/
theorem two_mul_kDominationNumber_add_card_high_le (k : ℕ) :
    2 * G.kDominationNumber k + (univ.filter fun v => 2 * k ≤ G.degree v + 1).card ≤
      2 * Fintype.card α := by
  let R := univ.filter fun v => 2 * k ≤ G.degree v + 1
  obtain ⟨A, hA, hs, hcut⟩ := large_side G R
  have hD : G.IsKDominating k Aᶜ := by
    intro v hv
    rw [mem_compl, not_not] at hv
    change k ≤ degTo G Aᶜ v
    have hd := (mem_filter.mp (hA hv)).2
    have hc : degTo G A v ≤ degTo G Aᶜ v :=
      (hcut v hv).trans (degTo_mono G (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) v)
    have he := degTo_compl G A v
    omega
  have hm := G.kDominationNumber_le_of_isKDominating hD
  rw [card_compl] at hm
  have := card_le_univ A
  change 2 * G.kDominationNumber k + R.card ≤ _
  omega

/-- If the minimum degree is at least `2 * k - 1`, half the vertices suffice. -/
theorem two_mul_kDominationNumber_le_card (k : ℕ) (hd : ∀ v, 2 * k ≤ G.degree v + 1) :
    2 * G.kDominationNumber k ≤ Fintype.card α := by
  have h := G.two_mul_kDominationNumber_add_card_high_le k
  rw [filter_true_of_mem (fun v _ => hd v), card_univ] at h
  omega

end SimpleGraph
