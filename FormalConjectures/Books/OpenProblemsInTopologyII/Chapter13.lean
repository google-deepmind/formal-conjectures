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
# On D-spaces

*Reference:* T. Eisworth, *On D-spaces*, in E. Pearl (ed.), *Open Problems in Topology II*,
Elsevier, 2007, Chapter 13, pp. 129–134. The problem numbers are the marginal numbers in
the book. Regular spaces are taken to be $T_3$. Question 9 explicitly varies separation.

B. Tsaban, [A solution of the D-space Problem](https://arxiv.org/abs/2609.08039),
Theorem 1.1 and §5, gives a counterexample under CH to Questions 1, 2, 4 and 6, and
an example under CH for Question 3. We state the underlying questions without CH.
The independence result with a prescribed cardinality $\aleph_1$ does not establish
independence of the unrestricted questions.
-/

@[expose] public section

open Set
open scoped Cardinal

namespace OpenProblemsInTopologyII.Chapter13

/-- Every assignment of open neighborhoods admits a closed discrete set of centers
whose assigned neighborhoods cover the space. -/
def IsDSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = univ

/-- In a compact $T_1$ space a finite set of centers suffices. -/
@[category test, AMS 54]
theorem isDSpace_of_compact (X : Type*) [TopologicalSpace X] [T1Space X] [CompactSpace X] :
    IsDSpace X := by
  intro N h
  obtain ⟨D, _, hD⟩ := isCompact_univ.elim_nhds_subcover N
    (fun x _ ↦ (h x).1.mem_nhds (h x).2)
  exact ⟨D, D.finite_toSet.isClosed, D.finite_toSet.isDiscrete, univ_subset_iff.mp hD⟩

/-- Question 1. Is every regular Lindelöf space a $D$-space? -/
@[category research open, question, AMS 3 54]
theorem problem_336 :
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → LindelofSpace X → IsDSpace X := by
  sorry

/-- Question 1, hereditary variant. Is every regular hereditarily Lindelöf space a $D$-space? -/
@[category research open, question, AMS 3 54]
theorem problem_336_hereditary :
    ∀ (X : Type*) (_ : TopologicalSpace X),
      T3Space X → HereditarilyLindelofSpace X → IsDSpace X := by
  sorry

/-- Question 2. Is every regular paracompact space a $D$-space? -/
@[category research open, question, AMS 3 54]
theorem problem_337 :
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → ParacompactSpace X → IsDSpace X := by
  sorry

variable {X : Type*} [TopologicalSpace X]

/-- An open cover expressed as a set of subsets, so multiplicities play no role. -/
def CoversByOpens (C : Set (Set X)) : Prop :=
  (∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = univ

/-- Every member of the first family is contained in a member of the second. -/
def Refines (F C : Set (Set X)) : Prop :=
  ∀ U ∈ F, ∃ V ∈ C, U ⊆ V

/-- The cover has a point-finite open refinement. -/
def HasPointFiniteRefinement (C : Set (Set X)) : Prop :=
  ∃ F : Set (Set X), CoversByOpens F ∧ Refines F C ∧ ∀ x, {U ∈ F | x ∈ U}.Finite

/-- Each countable open cover has a point-finite open refinement. -/
def IsCountablyMetacompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set (Set X), CoversByOpens C → C.Countable → HasPointFiniteRefinement C

/-- Each open cover has a closed refinement that is a countable union of discrete
families. A neighborhood of every point meets at most one member of each fixed family. -/
def IsSubparacompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set (Set X), CoversByOpens C →
    ∃ F : ℕ → Set (Set X), (⋃ n, ⋃₀ F n) = univ ∧
      ∀ n, Refines (F n) C ∧ (∀ U ∈ F n, IsClosed U) ∧
        ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
          {U ∈ F n | (V ∩ U).Nonempty}.Subsingleton

/-- Question 3. Is there a regular subparacompact or metacompact space that fails
to be a $D$-space? -/
@[category research open, question, AMS 3 54]
theorem problem_338 :
    ∃ (X : Type*) (_ : TopologicalSpace X), T3Space X ∧
      (IsSubparacompact X ∨ ∀ C : Set (Set X), CoversByOpens C → HasPointFiniteRefinement C) ∧
      ¬ IsDSpace X := by
  sorry

/-- Weak $\theta$-refinability as defined on p. 130. Each level covers the space.
The level witnessing point-finiteness may depend on the point. -/
def IsWeaklyThetaRefinable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set (Set X), CoversByOpens C →
    ∃ F : ℕ → Set (Set X), (∀ n, CoversByOpens (F n) ∧ Refines (F n) C) ∧
      ∀ x, ∃ n, {U ∈ F n | x ∈ U}.Finite

/-- Question 4. Is every countably metacompact weakly $\theta$-refinable regular
space a $D$-space? -/
@[category research open, question, AMS 3 54]
theorem problem_339 :
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → IsCountablyMetacompact X →
      IsWeaklyThetaRefinable X → IsDSpace X := by
  sorry

/-- Question 4, Tychonoff variant. Is every countably metacompact weakly
$\theta$-refinable Tychonoff space a $D$-space? -/
@[category research open, question, AMS 3 54]
theorem problem_339_tychonoff :
    ∀ (X : Type*) (_ : TopologicalSpace X), T35Space X → IsCountablyMetacompact X →
      IsWeaklyThetaRefinable X → IsDSpace X := by
  sorry

/-- Question 5. Is every regular countably metacompact $\sigma$-metrizable space a
$D$-space? The metrizable subspaces need not be closed. -/
@[category research open, question, AMS 54]
theorem problem_340 :
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → IsCountablyMetacompact X →
      (∃ s : ℕ → Set X, (⋃ n, s n) = univ ∧ ∀ n, TopologicalSpace.MetrizableSpace (s n)) →
      IsDSpace X := by
  sorry

/-- Each open cover has an open refinement that is a countable union of pairwise
disjoint families. Only the union needs to cover the space. -/
def IsScreenable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set (Set X), CoversByOpens C →
    ∃ F : ℕ → Set (Set X), CoversByOpens (⋃ n, F n) ∧ Refines (⋃ n, F n) C ∧
      ∀ n, (F n).PairwiseDisjoint id

/-- Question 6. Is every regular screenable space a $D$-space? -/
@[category research open, question, AMS 3 54]
theorem problem_341 :
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → IsScreenable X → IsDSpace X := by
  sorry

/-- Question 6, Tychonoff variant. Is every screenable Tychonoff space a $D$-space? -/
@[category research open, question, AMS 3 54]
theorem problem_341_tychonoff :
    ∀ (X : Type*) (_ : TopologicalSpace X), T35Space X → IsScreenable X → IsDSpace X := by
  sorry

universe u

/-- The extent and Lindelöf number have the same infinite cardinal upper bounds.
This normalizes both invariants to at least $\aleph_0$, including on finite subspaces. -/
def ExtentEqLindelofNumber (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ((∀ D : Set Y, IsClosed D → IsDiscrete D → #D ≤ κ) ↔
      ∀ C : Set (Set Y), CoversByOpens C → ∃ F ⊆ C, ⋃₀ F = univ ∧ #F ≤ κ)

/-- Question 7. Must a regular space whose every subspace has equal extent and Lindelöf
number be a $D$-space? [Nyikos, Example 1.4](https://people.math.sc.edu/nyikos/Dspaces.pdf)
gives a counterexample. -/
@[category research solved, question, AMS 3 54]
theorem problem_342 :
    ¬ ∀ (X : Type*) (_ : TopologicalSpace X),
      T3Space X → (∀ Y : Set X, ExtentEqLindelofNumber Y) → IsDSpace X := by
  sorry

/-- Question 8. If $X$ is Tychonoff and $C_p(X)$ is Lindelöf, is $C_p(X)$ a $D$-space?
The functions carry the subspace topology from $\mathbb R^X$. -/
@[category research open, question, AMS 54]
theorem problem_343 :
    ∀ (X : Type*) (_ : TopologicalSpace X), T35Space X →
      LindelofSpace {f : X → ℝ // Continuous f} → IsDSpace {f : X → ℝ // Continuous f} := by
  sorry

/-- The two subspaces have the induced topology and may overlap. -/
def IsUnionOfTwoDSpaces (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ A B : Set X, A ∪ B = univ ∧ IsDSpace A ∧ IsDSpace B

/-- Question 9. Is a $T_1$ space covered by two $D$-subspaces a $D$-space?
[Soukup and Szeptycki](https://doi.org/10.4064/fm220-2-3) give a Hausdorff
counterexample under $\diamondsuit$. -/
@[category research open, question, AMS 3 54]
theorem problem_344 :
    ∀ (X : Type*) (_ : TopologicalSpace X), T1Space X → IsUnionOfTwoDSpaces X → IsDSpace X := by
  sorry

/-- Question 9, Hausdorff variant. Is a Hausdorff space covered by two $D$-subspaces
a $D$-space? The counterexample under $\diamondsuit$ applies here as well. -/
@[category research open, question, AMS 3 54]
theorem problem_344_hausdorff :
    ∀ (X : Type*) (_ : TopologicalSpace X), T2Space X → IsUnionOfTwoDSpaces X → IsDSpace X := by
  sorry

/-- Question 9, regular variant. Is a regular space covered by two $D$-subspaces a $D$-space? -/
@[category research open, question, AMS 54]
theorem problem_344_regular :
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → IsUnionOfTwoDSpaces X → IsDSpace X := by
  sorry

/-- Question 9, Tychonoff variant. Is a Tychonoff space covered by two $D$-subspaces
a $D$-space? -/
@[category research open, question, AMS 54]
theorem problem_344_tychonoff :
    ∀ (X : Type*) (_ : TopologicalSpace X), T35Space X → IsUnionOfTwoDSpaces X → IsDSpace X := by
  sorry

/-- Question 10. Is a countably compact regular space covered by countably many
$D$-subspaces compact? [Peng](https://doi.org/10.1016/j.topol.2007.01.020) proved this. -/
@[category research solved, question, AMS 54]
theorem problem_345 :
    ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → CountablyCompactSpace X →
      (∃ s : ℕ → Set X, (⋃ n, s n) = univ ∧ ∀ n, IsDSpace (s n)) → CompactSpace X := by
  sorry

end OpenProblemsInTopologyII.Chapter13
