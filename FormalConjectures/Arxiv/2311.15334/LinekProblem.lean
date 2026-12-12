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
# Linek's question and Conjecture 1 on independent sets of trees

For a graph `G`, let `i(G)` be the number of independent sets of `G`, including the empty set. This
is the Merrifield–Simmons index, also called the Fibonacci number of a graph. Section 3.1 of the
paper credits Linek with asking whether infinitely many positive integers are not of the form
`i(T)` for a tree `T`. The paper separately states, as its Conjecture 1, that all but finitely many
positive integers are of this form. It notes that this was posed as a conjecture attributed to
Wagner, who attributes it to Li, Li and Wang, and says the authors believe it is false. The Lean
statement below is Conjecture 1 as written. Law checked by computer that, among the integers up to
`832040`, only `823` are not of this form (see
[Chan, Heilman and Panova, §1](https://arxiv.org/abs/2604.19094)).

*Reference:* [The number of independent sets in bipartite graphs and benzenoids](https://arxiv.org/abs/2311.15334)

**The number of independent sets in bipartite graphs and benzenoids**
by *Michael Han, Sycamore Herlihy, Kirsti Kuenzel, Daniel Martin and Rachel Schmidt*
-/

@[expose] public section

namespace Arxiv.«2311.15334»

/-- The number of independent sets of a finite graph, including the empty set
(the Merrifield–Simmons index). -/
noncomputable def indepCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Finset V // G.IsIndepSet (s : Set V)}

/-- **Conjecture 1** of Han et al., attributed there to Wagner and to Li, Li and Wang. Han et al.
believe it is false. It is related to a question of Linek. All but finitely many positive integers
are the number of independent sets of some tree. -/
@[category research open, AMS 5]
theorem linek_conjecture :
    {n : ℕ | 0 < n ∧
      ¬ ∃ (m : ℕ) (T : SimpleGraph (Fin m)), T.IsTree ∧ indepCount T = n}.Finite := by
  sorry

end Arxiv.«2311.15334»
