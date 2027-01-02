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
# Problem 13.49

by I. V. Protasov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.49.
-/

@[expose] public section

namespace Kourovka.«13.49»

/-- The set of free ultrafilters on a topological group $G$ that converge to the identity.
An ultrafilter is free if it is not principal. -/
def freeUltrafiltersAtIdentity (G : Type*) [Group G] [TopologicalSpace G] :
    Set (Ultrafilter G) :=
  {U | (∀ x : G, U ≠ pure x) ∧ (U : Filter G) ≤ nhds 1}

/--
(V. I. Malykhin). If there are infinitely many free ultrafilters on a topological group converging
to the identity, can the group be partitioned into two dense subsets?

The answer is yes. For Hausdorff topological groups this is proved in Lean
([Nilradical, result record for Kourovka 13.49](https://nilradical.ai/results/kourovka-13-49/)).
The same conclusion holds without the Hausdorff assumption: if the closure $N$ of the identity is
nontrivial, then $N$ is a subgroup and every nonempty open set is a union of cosets of $N$, so a
transversal of those cosets and its complement are both dense.
-/
@[category research solved, question, AMS 20 22 54]
theorem kourovka_13_49 :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      (freeUltrafiltersAtIdentity G).Infinite →
      ∃ A B : Set G, Disjoint A B ∧ A ∪ B = Set.univ ∧ Dense A ∧ Dense B := by
  sorry

/-- A discrete topological group has no free ultrafilters converging to the identity. -/
@[category test, AMS 20 22 54]
theorem freeUltrafiltersAtIdentity_eq_empty (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : freeUltrafiltersAtIdentity G = ∅ := by
  ext U
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hfree, hconv⟩
  have h1 : ({1} : Set G) ∈ U := hconv (by simp)
  apply hfree 1
  apply Ultrafilter.ext
  intro s
  rw [Ultrafilter.mem_pure]
  constructor
  · intro hs
    have : ({1} : Set G) ∩ s ∈ U := Filter.inter_mem h1 hs
    obtain ⟨x, hx, hxs⟩ := Ultrafilter.nonempty_of_mem this
    have hx1 : x = 1 := hx
    exact hx1 ▸ hxs
  · intro hs
    exact Filter.mem_of_superset h1 (by simpa using hs)

end Kourovka.«13.49»
