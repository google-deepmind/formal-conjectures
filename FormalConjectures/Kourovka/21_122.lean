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
# Problem 21.122

by P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.122.
-/

@[expose] public section

namespace Kourovka.«21.122»

open Cardinal hiding aleph0

/--
The set of values of a group word $w$ on $n$ letters in a group $G$, that is, the set of all
elements $w(g_1, \dots, g_n)$ with $g_1, \dots, g_n \in G$.
-/
def wordValues {n : ℕ} (w : FreeGroup (Fin n)) (G : Type*) [Group G] : Set G :=
  Set.range fun v : Fin n → G => FreeGroup.lift v w

/--
A topological group is *profinite* if it is compact, Hausdorff and totally disconnected.
-/
def IsProfiniteGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G

/--
Let $w$ be a group word, and $G$ a profinite group. Is it true that the cardinality of the set
of $w$-values in $G$ is either finite or at least continuum?

The answer is negative: there is a
[counterexample](https://nilradical.ai/results/kourovka-21-122/), a profinite group whose set of
fourth powers is countably infinite. See also the
[Lean formalization](https://github.com/alunik/kourovka-lean/blob/052b8f6d86626f152580e437ca15ba5ca5cd2004/Kourovka/Problem21122/K21122/Theorem.lean).
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_122 :
    ¬ (∀ (n : ℕ) (w : FreeGroup (Fin n)) (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsProfiniteGroup G →
        (wordValues w G).Finite ∨ 𝔠 ≤ Cardinal.mk (wordValues w G)) := by
  sorry

/-- The values of the trivial word form the singleton $\{1\}$. -/
@[category test, AMS 20]
theorem wordValues_one {n : ℕ} (G : Type*) [Group G] :
    wordValues (1 : FreeGroup (Fin n)) G = {1} := by
  ext g
  simp [wordValues]

/-- The set of values of the trivial word is finite. -/
@[category test, AMS 20]
theorem finite_wordValues_one {n : ℕ} (G : Type*) [Group G] :
    (wordValues (1 : FreeGroup (Fin n)) G).Finite := by
  rw [wordValues_one]
  exact Set.finite_singleton 1

/-- Every finite group is profinite for the discrete topology. -/
@[category test, AMS 20]
theorem isProfiniteGroup_of_finite (G : Type*) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] : IsProfiniteGroup G := by
  refine ⟨⟨⟩, inferInstance, inferInstance, inferInstance⟩

end Kourovka.«21.122»
