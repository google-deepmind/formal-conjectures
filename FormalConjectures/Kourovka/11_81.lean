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
# Problem 11.81

by I. V. Protasov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.81.
-/

@[expose] public section

namespace Kourovka.«11.81»

open scoped Pointwise
open Topology

/-- A topological group is $F$-balanced if for every subset $X$ and every neighborhood $U$ of the
identity there is a neighborhood $V$ of the identity such that $VX \subseteq XU$. -/
def IsFBalanced (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Set G) (U : Set G), U ∈ 𝓝 (1 : G) →
    ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧ V * X ⊆ X * U

/-- A topological group is balanced if the identity has a basis of neighborhoods consisting of
sets invariant under conjugation. -/
def IsBalanced (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Set G, U ∈ 𝓝 (1 : G) →
    ∃ W : Set G, W ∈ 𝓝 (1 : G) ∧ W ⊆ U ∧
      ∀ g x : G, g * x * g⁻¹ ∈ W ↔ x ∈ W

/--
Is every $F$-balanced topological group balanced?

The answer is yes. Peng, Xie and Yang identify $F$-balance with the FSIN property and prove that
every Hausdorff FSIN group is SIN, hence balanced
([L.-X. Peng, L.-H. Xie, Z. Yang, arXiv:2609.07438, Theorems 1.1 and 3.8](https://arxiv.org/abs/2609.07438)).
The Hausdorff hypothesis can be dropped: $F$-balance passes to the quotient by the closure of the
identity, and every neighbourhood of the identity contains a smaller neighbourhood saturated by
that closure, so invariant neighbourhoods in the quotient pull back to a basis of invariant
neighbourhoods in the original group.
-/
@[category research solved, question, AMS 20 22]
theorem kourovka_11_81 :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      IsFBalanced G → IsBalanced G := by
  sorry

/-- Every commutative topological group is balanced. -/
@[category test, AMS 20 22]
theorem isBalanced_of_commGroup (G : Type*) [CommGroup G] [TopologicalSpace G] :
    IsBalanced G := by
  intro U hU
  refine ⟨U, hU, Set.Subset.rfl, ?_⟩
  intro g x
  simp [mul_comm g x]

end Kourovka.«11.81»
