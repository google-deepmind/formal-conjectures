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
# First countable, countably compact, noncompact spaces

*References:*
* P. J. Nyikos, *First countable, countably compact, noncompact spaces*, in E. Pearl (ed.),
  *Open Problems in Topology II*, Elsevier, 2007, Chapter 25, pp. 217–224.
* L. F. Aurichi, *Examples from trees, related to discrete subsets, pseudo-radiality and
  ω-boundedness*, Topology and its Applications 156 (2009), 775–782. This answers Problem 2.

Nyikos assumes all spaces are Hausdorff. Problem 1 asks for an example in ZFC,
so the existence statement has no additional set-theoretic hypotheses.
-/

@[expose] public section

open TopologicalSpace Cardinal

namespace OpenProblemsInTopologyII.Chapter25

/-- Problem 1 (454). Is there a separable first countable Hausdorff space that is
countably compact but noncompact? -/
@[category research open, question, AMS 3 54]
theorem problem_454 :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ SeparableSpace X ∧ FirstCountableTopology X ∧
        CountablyCompactSpace X ∧ ¬ CompactSpace X := by
  sorry

/-- A space is $\omega$-bounded if every countable subset has compact closure. -/
def IsOmegaBounded (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, s.Countable → IsCompact (closure s)

/-- Problem 2 (455). Is there a first countable $\omega$-bounded Hausdorff space
that is not strongly $\omega$-bounded, i.e. in which some $\sigma$-compact subset
has noncompact closure? -/
@[category research solved, question, AMS 54]
theorem problem_455 :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ FirstCountableTopology X ∧ IsOmegaBounded X ∧
        ∃ s : Set X, IsSigmaCompact s ∧ ¬ IsCompact (closure s) := by
  sorry

/--
A cofinal Kurepa family on $Y$ consists of countably infinite subsets of $Y$.
Each countable subset of $Y$ lies in a member of the family and has only countably
many distinct traces of members on it. The covering condition forces $Y$ to be the
union of the family.
-/
def IsCofinalKurepaFamily {Y : Type*} (F : Set (Set Y)) : Prop :=
  (∀ s ∈ F, s.Countable ∧ s.Infinite) ∧
    ∀ a : Set Y, a.Countable → (∃ s ∈ F, a ⊆ s) ∧ ((fun s ↦ a ∩ s) '' F).Countable

/--
Problem 7 (461). Can zero-dimensionality be dropped from Theorem 3.2? For every
infinite cardinal $\kappa$, is the existence of a cofinal Kurepa family of size $\kappa$
equivalent to that of a locally metrizable $\omega$-bounded Hausdorff space of weight
$\kappa$?
-/
@[category research open, question, AMS 3 54]
theorem problem_461 :
    ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ →
      ((∃ (Y : Type) (F : Set (Set Y)), IsCofinalKurepaFamily F ∧ #F = κ) ↔
        ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ IsOmegaBounded X ∧
          (∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ MetrizableSpace U) ∧
          IsLeast {c | ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = c} κ) := by
  sorry

/-- Problem 9 (463). Is there a scattered countably compact $T_3$ space with a continuous
surjection onto $[0,1]$? Scatteredness means that each
nonempty subspace has an isolated point. -/
@[category research open, question, AMS 3 54]
theorem problem_463 :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T3Space X ∧ CountablyCompactSpace X ∧
        (∀ s : Set X, s.Nonempty → ∃ x : s, IsOpen ({x} : Set s)) ∧
        ∃ f : X → unitInterval, Continuous f ∧ Function.Surjective f := by
  sorry

end OpenProblemsInTopologyII.Chapter25
