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
# Problem 20.32

by B. Green

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.32.
-/

@[expose] public section

namespace Kourovka.«20.32»

/--
(E. Rapaport Strasser). The Lovász conjecture states that a vertex-transitive connected graph is
Hamiltonian. In the special case of Cayley graphs, one can ask the following. Consider a set $A$
which generates a group $G$ and is symmetric ($x \in A$ implies $x^{-1} \in A$). Is there a list
$a_1, a_2, \ldots, a_n$ of elements of $A$ such that $a_1, a_1a_2, a_1a_2a_3, \ldots,
a_1a_2\cdots a_n$ is a complete list of the elements of $G$?

Formalisation choices: $G$ is a finite group (otherwise no finite list can exhaust $G$). "Complete
list" is read as a list without repetitions, so $n = |G|$ and the partial products
$a_1 \cdots a_k$ ($1 \le k \le n$) form a bijection onto $G$ (without this the question is
trivial, since a walk visiting every element exists by connectedness). The entries $a_i$ may
repeat. The case where $A$ is empty is only possible for the trivial group, for which $n = 1$ and
there is no list of elements of $A$; this degenerate case is excluded by requiring `A` to be
nonempty.

This asks for a Hamiltonian path in the Cayley graph. A Hamiltonian cycle through $1$ gives such a
list, so `CayleyGraphHamiltonicity.cayley_graph_hamiltonicity` implies this statement when
$|G| \ge 3$.
-/
@[category research open, question, AMS 5 20]
theorem kourovka_20_32 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G) (A : Set G), A.Nonempty →
      (∀ x ∈ A, x⁻¹ ∈ A) → Subgroup.closure A = ⊤ →
        ∃ a : Fin (Nat.card G) → G, (∀ i, a i ∈ A) ∧
          Function.Bijective (fun k : Fin (Nat.card G) ↦
            ((List.ofFn a).take (k + 1)).prod) := by
  sorry

end Kourovka.«20.32»
