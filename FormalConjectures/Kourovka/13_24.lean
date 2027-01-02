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
# Problem 13.24

by E. G. Zelenyuk

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.24.
-/

@[expose] public section

namespace Kourovka.«13.24»

/--
Let $G$ be a non-discrete Hausdorff topological group with only finitely many ultrafilters that
converge to
the identity. Does $G$ contain a countable open subgroup of exponent $2$?

This is known when $G$ is countable (E. G. Zelenyuk, 1997). The topology is assumed Hausdorff, as
on the first page of Zelenyuk's 1997 paper. Without this assumption the statement fails: with the
indiscrete topology on the cyclic group of order three, all three principal ultrafilters converge
to the identity and there are no others, while the only open subgroup is the whole group, which has
exponent three.
An open subgroup of a non-discrete group cannot be trivial, so the condition that every element
of the subgroup has square $1$ means that its exponent is exactly $2$.

The answer to the Hausdorff question is affirmative. Nilradical's pinned Lean theorem
$\texttt{K1324.kourovka\_13\_24}$ proves the Hausdorff version. [Nilradical's proof and
verification record](https://nilradical.ai/results/kourovka-13-24/).
-/
@[category research solved, question, AMS 20 22 54]
theorem kourovka_13_24 :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
      ¬ DiscreteTopology G →
      {U : Ultrafilter G | (U : Filter G) ≤ nhds 1}.Finite →
        ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G).Countable ∧
          ∀ h : H, h ^ 2 = 1 := by
  sorry

/-- The principal ultrafilter at the identity converges to the identity. -/
@[category test, AMS 20 22 54]
theorem pure_one_converges (G : Type*) [Group G] [TopologicalSpace G] :
    ((pure 1 : Ultrafilter G) : Filter G) ≤ nhds 1 := by
  exact pure_le_nhds 1

end Kourovka.«13.24»
