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
# Problem 6.29

by O. V. Mel'nikov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.29.
-/

@[expose] public section

namespace Kourovka.«6.29»

/-- The group of topological automorphisms of a topological group $G$: the algebraic
automorphisms that are continuous and have continuous inverse. -/
def topologicalAut (G : Type*) [Group G] [TopologicalSpace G] : Subgroup (MulAut G) where
  carrier := {f | Continuous f ∧ Continuous f.symm}
  one_mem' := ⟨continuous_id, continuous_id⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' := by
    intro f hf
    exact ⟨hf.2, hf.1⟩

/--
Suppose that a finite group $A$ is isomorphic to the group of all topological automorphisms of a
locally compact group $G$. Does there always exist a discrete group whose automorphism group is
isomorphic to $A$?

Locally compact groups are taken to be Hausdorff, as is standard. The group $A$ is finite, and
the desired group is an abstract group, equivalently a group with the discrete topology.

The answer is negative. The pinned theorem
$\texttt{K629.kourovka\_6\_29}$ gives a compact Hausdorff group whose finite topological
automorphism group is excluded as the full automorphism group of every abstract group. Compactness
supplies local compactness, and the continuous multiplicative self-equivalences are exactly the
subgroup used here. [Nilradical's counterexample and verification
record](https://nilradical.ai/results/kourovka-6-29/). The statement is recorded here in negated
form.
-/
@[category research solved, question, AMS 20 22]
theorem kourovka_6_29 :
    ¬ (∀ (A : Type) [Group A], Finite A →
        ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
          [LocallyCompactSpace G] [T2Space G],
          Nonempty (A ≃* topologicalAut G) →
            ∃ (D : Type) (_ : Group D), Nonempty (MulAut D ≃* A) ) := by
  sorry

/-- Every algebraic automorphism of a discrete group is a topological automorphism. -/
@[category test, AMS 20]
theorem topologicalAut_eq_top (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    topologicalAut G = ⊤ := by
  ext f
  simp only [Subgroup.mem_top, iff_true]
  exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩

end Kourovka.«6.29»
