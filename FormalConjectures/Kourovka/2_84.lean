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
# Conjecture 2.84

by V. P. Shunkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 2.84.
- [DS26] B. G. Di Siena, *On products of two locally nilpotent groups*,
  [ProofForum PF:2026.000050](https://www.proofforum.org/abs/PF:2026.000050) (2026).
- [Uy26] A. Uyar, *Locally Finite Groups as Exact Products of Two $p$-Groups: Shunkov's Question
  and Universal Factorizations*,
  [doi:10.5281/zenodo.25305757](https://doi.org/10.5281/zenodo.25305757) (2026).
-/

@[expose] public section

namespace Kourovka.«2.84»

/--
Suppose that a locally finite group $G$ is a product of two locally nilpotent subgroups. Is $G$
necessarily locally soluble?

A group is locally finite (locally nilpotent, locally soluble) if every finitely generated
subgroup is finite (nilpotent, soluble). The group $G$ is the product of $A$ and $B$ if every
element of $G$ is $ab$ with $a\in A$ and $b\in B$.

The answer is negative by [DS26, Theorem 1.1 and Corollary 1.2]: for every prime $p$ there is a
countably infinite locally finite group $G = AB$ in which $A$ and $B$ are $p$-subgroups and $G$
contains a copy of the alternating group $\mathrm{Alt}(5)$. [Uy26] gives a separate construction
with $A \cap B = 1$, together with a Lean formalization.
-/
@[category research solved, question, AMS 20]
theorem kourovka_2_84 :
    ¬ ∀ (G : Type) (_ : Group G), (∀ s : Finset G, Finite (Subgroup.closure (s : Set G))) →
      ∀ A B : Subgroup G,
        (∀ s : Finset G, (s : Set G) ⊆ A → Group.IsNilpotent (Subgroup.closure (s : Set G))) →
        (∀ s : Finset G, (s : Set G) ⊆ B → Group.IsNilpotent (Subgroup.closure (s : Set G))) →
        (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
          ∀ s : Finset G, Group.IsSolvable (Subgroup.closure (s : Set G)) := by
  sorry

end Kourovka.«2.84»
