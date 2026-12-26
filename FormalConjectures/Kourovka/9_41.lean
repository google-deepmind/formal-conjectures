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
# Problem 9.41

by P. M. Neumann

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 9.41.
-/

@[expose] public section

namespace Kourovka.«9.41»

/-- A $k$-section of $\mathbb{N}$ is an unordered partition of $\mathbb{N}$ into $k$ infinite
sets. -/
def IsSection (k : ℕ) (P : Set (Set ℕ)) : Prop :=
  P.ncard = k ∧ (∀ A ∈ P, A.Infinite) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ

/-- The image of a section under a permutation. -/
def sectionImage (g : Equiv.Perm ℕ) (P : Set (Set ℕ)) : Set (Set ℕ) :=
  (fun A : Set ℕ => g '' A) '' P

/-- A permutation group is transitive on $k$-sections if it maps any $k$-section to any other
$k$-section. -/
def TransitiveOnSections (G : Subgroup (Equiv.Perm ℕ)) (k : ℕ) : Prop :=
  ∀ P Q : Set (Set ℕ), IsSection k P → IsSection k Q →
    ∃ g ∈ G, sectionImage g P = Q

/--
Let $\Omega$ be a countably infinite set. For $k \ge 2$, a $k$-section of $\Omega$ is a partition
of $\Omega$ as a union of $k$ infinite sets.

b) Does there exist a group that is transitive on $k$-sections but not on $(k+1)$-sections?

We take $\Omega = \mathbb{N}$ and ask whether such a permutation group exists for some
$k \ge 2$. The sections are unordered partitions.
-/
@[category research open, question, AMS 20]
theorem kourovka_9_41 :
    ∃ (k : ℕ), 2 ≤ k ∧ ∃ G : Subgroup (Equiv.Perm ℕ),
      TransitiveOnSections G k ∧ ¬ TransitiveOnSections G (k + 1) := by
  sorry

/-- The identity permutation fixes every section. -/
@[category test, AMS 20]
theorem sectionImage_one (P : Set (Set ℕ)) : sectionImage 1 P = P := by
  simp [sectionImage]

end Kourovka.«9.41»
