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
public import FormalConjectures.Paper.Homogenous

/-!
# Homogeneous compacta

*Reference:* Jan van Mill, *Homogeneous compacta*, in E. Pearl (ed.),
*Open Problems in Topology II*, Elsevier, 2007, Chapter 21, pp. 189–195.

Problems 424 and 427 are already stated as
`Homogeneous.homogeneousSpace_exists_inj_tendsto` and
`Homogeneous.homogeneousSpace_exists_surjective`, respectively.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter21

open TopologicalSpace Homogeneous
open scoped Cardinal

/--
Problem 425 (Problem 2, van Douwen). Is there a homogeneous compact Hausdorff space
with cellularity greater than $\mathfrak c$?

The cellularity exceeds $\mathfrak c$ precisely when some family of pairwise disjoint
nonempty open sets has cardinality greater than $\mathfrak c$.
-/
@[category research open, question, AMS 3 54]
theorem problem_425 :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ CompactSpace X ∧ HomogeneousSpace X ∧
      ∃ U : Set (Set X), 𝔠 < #U ∧ U.PairwiseDisjoint id ∧ ∀ u ∈ U, IsOpen u ∧ u.Nonempty := by
  sorry

/--
Problem 426 (Problem 3, Arhangel'skiĭ). Is every homogeneous compact Hausdorff space
of countable tightness first countable?

Countable tightness means that each point of the closure of a set $A$ lies in the
closure of some countable subset of $A$.
-/
@[category research open, question, AMS 3 54]
theorem problem_426 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X → HomogeneousSpace X →
      (∀ (A : Set X) (x : X), x ∈ closure A → ∃ B ⊆ A, B.Countable ∧ x ∈ closure B) →
        FirstCountableTopology X := by
  sorry

end OpenProblemsInTopologyII.Chapter21
