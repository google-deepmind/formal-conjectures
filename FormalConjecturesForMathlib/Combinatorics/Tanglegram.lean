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

public import FormalConjecturesForMathlib.Combinatorics.PhylogeneticTree
public import Mathlib.Data.Fintype.Basic

/-!
# Tanglegrams

A tanglegram is a pair of rooted binary phylogenetic trees, with a perfect matching between
leaves of the two trees. We label each matched pair by a single element of a common finite
label type. Relabeling the pairs acts simultaneously on the two trees, leaving their roles
as left and right trees fixed.

* [Anderson et al., *Analogies between the crossing number and the tangle crossing
  number*](https://arxiv.org/abs/1709.08119), §1.
-/

@[expose] public section

open RootedPhylogeneticTree

/-- Two binary phylogenetic trees with common leaf labels, encoding the matching of their leaves. -/
structure Tanglegram (α : Type*) [Fintype α] [DecidableEq α] where
  left : RootedPhylogeneticTree (Finset.univ : Finset α)
  right : RootedPhylogeneticTree (Finset.univ : Finset α)
  left_binary : left.IsBinary
  right_binary : right.IsBinary

namespace Tanglegram

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two tanglegrams are isomorphic if a single permutation of their matched leaf labels maps
both the left and the right cluster families onto the corresponding families of the other. -/
def Isomorphic (T U : Tanglegram α) : Prop :=
  ∃ e : Equiv.Perm α,
    mapClusters e.toEmbedding T.left.clusters = U.left.clusters ∧
    mapClusters e.toEmbedding T.right.clusters = U.right.clusters

/-- The tanglegrams obtained by deleting matched pair `a` from `T` and matched pair `b` from `U`
are isomorphic. A bijection between surviving labels is extended by sending `a` to `b`. -/
def CardIsomorphic (T U : Tanglegram α) (a b : α) : Prop :=
  ∃ e : Equiv.Perm α, e a = b ∧
    mapClusters e.toEmbedding (T.left.restrictClusters (Finset.univ.erase a)) =
      U.left.restrictClusters (Finset.univ.erase b) ∧
    mapClusters e.toEmbedding (T.right.restrictClusters (Finset.univ.erase a)) =
      U.right.restrictClusters (Finset.univ.erase b)

/-- Equality of the multidecks of all one-pair deletions, up to tanglegram isomorphism.
Each deleted matched pair has its own card. A permutation pairs up the cards of the two
multidecks, so repeated isomorphism types are counted with multiplicity. -/
def HasSameMultideck (T U : Tanglegram α) : Prop :=
  ∃ e : Equiv.Perm α, ∀ a, T.CardIsomorphic U a (e a)

@[refl] theorem Isomorphic.refl (T : Tanglegram α) : T.Isomorphic T :=
  ⟨Equiv.refl α, mapClusters_refl _, mapClusters_refl _⟩

@[symm] theorem Isomorphic.symm {T U : Tanglegram α} (h : T.Isomorphic U) : U.Isomorphic T := by
  obtain ⟨e, hL, hR⟩ := h
  exact ⟨e.symm, by rw [← hL, mapClusters_symm], by rw [← hR, mapClusters_symm]⟩

@[trans] theorem Isomorphic.trans {T U V : Tanglegram α} (h₁ : T.Isomorphic U)
    (h₂ : U.Isomorphic V) : T.Isomorphic V := by
  obtain ⟨e, heL, heR⟩ := h₁
  obtain ⟨f, hfL, hfR⟩ := h₂
  exact ⟨e.trans f, by rw [mapClusters_equiv_trans, heL, hfL],
    by rw [mapClusters_equiv_trans, heR, hfR]⟩

theorem CardIsomorphic.symm {T U : Tanglegram α} {a b : α} (h : T.CardIsomorphic U a b) :
    U.CardIsomorphic T b a := by
  obtain ⟨e, he, hL, hR⟩ := h
  exact ⟨e.symm, by rw [← he, e.symm_apply_apply],
    by rw [← hL, mapClusters_symm], by rw [← hR, mapClusters_symm]⟩

theorem CardIsomorphic.trans {T U V : Tanglegram α} {a b c : α}
    (h₁ : T.CardIsomorphic U a b) (h₂ : U.CardIsomorphic V b c) : T.CardIsomorphic V a c := by
  obtain ⟨e, he, heL, heR⟩ := h₁
  obtain ⟨f, hf, hfL, hfR⟩ := h₂
  exact ⟨e.trans f, by simp [he, hf], by rw [mapClusters_equiv_trans, heL, hfL],
    by rw [mapClusters_equiv_trans, heR, hfR]⟩

@[refl] theorem HasSameMultideck.refl (T : Tanglegram α) : T.HasSameMultideck T :=
  ⟨Equiv.refl α, fun _ ↦ ⟨Equiv.refl α, rfl, mapClusters_refl _, mapClusters_refl _⟩⟩

@[symm] theorem HasSameMultideck.symm {T U : Tanglegram α} (h : T.HasSameMultideck U) :
    U.HasSameMultideck T := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun b ↦ by simpa using (he (e.symm b)).symm⟩

@[trans] theorem HasSameMultideck.trans {T U V : Tanglegram α} (h₁ : T.HasSameMultideck U)
    (h₂ : U.HasSameMultideck V) : T.HasSameMultideck V := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨f, hf⟩ := h₂
  exact ⟨e.trans f, fun a ↦ (he a).trans (hf (e a))⟩

end Tanglegram
