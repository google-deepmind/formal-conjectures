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
# Problem 8.50

by P. M. Neumann

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 8.50.
-/

@[expose] public section

namespace Kourovka.«8.50»

/--
P. M. Neumann exhibited a finitely generated soluble group $G$ of derived length $3$ and a
non-zero cyclic $\mathbb{Z}G$-module $V$ such that $V \cong V \oplus V$.
Can this be done with $G$ metabelian? Neumann conjectured that it cannot.

As in Neumann's example, $G$ is required to be finitely generated.

The answer is affirmative. Nilradical's pinned theorem $\texttt{Neumann.kourovka\_8\_50}$ proves
exactly this existential statement: a finitely generated metabelian group with a nonzero cyclic
integral group-ring module isomorphic to its square. [Solution and verification
record](https://nilradical.ai/results/kourovka-8-50/).
-/
@[category research solved, question, AMS 16 20]
theorem kourovka_8_50 :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Subgroup.derivedSeries G 2 = ⊥ ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (MonoidAlgebra ℤ G) V),
        Nontrivial V ∧ (∃ v : V, Submodule.span (MonoidAlgebra ℤ G) {v} = ⊤) ∧
          Nonempty (V ≃ₗ[MonoidAlgebra ℤ G] (V × V)) := by
  sorry

/-- The zero module is cyclic. -/
@[category test, AMS 20]
theorem zero_module_cyclic (G : Type*) [Group G] :
    ∃ v : PUnit.{1}, Submodule.span (MonoidAlgebra ℤ G) {v} = ⊤ := by
  refine ⟨PUnit.unit, ?_⟩
  ext x
  simp only [Submodule.mem_top, iff_true]
  have : x = 0 := Subsingleton.elim _ _
  rw [this]
  exact Submodule.zero_mem _

end Kourovka.«8.50»
