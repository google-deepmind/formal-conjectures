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
# Problem 1.87

by A. L. Shmel'kin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 1.87.
-/

@[expose] public section

namespace Kourovka.«1.87»

/-- A group with no nontrivial identities has a finite basis of identities. -/
@[category test, AMS 20]
theorem hasFiniteBasisOfIdentities_of_trivial (G : Type*) [Group G]
    (h : ∀ w ∈ GroupIdentities.identities G, w = 1) : GroupIdentities.HasFiniteBasisOfIdentities G := by
  refine ⟨∅, Set.finite_empty, Set.empty_subset _, ?_⟩
  intro w hw
  rw [h w hw]
  exact Subgroup.one_mem _

/--
Do the identities of every matrix group over a field have a finite basis?

A matrix group is a subgroup of the general linear group $\mathrm{GL}_n(K)$ for some $n$.
-/
@[category research open, question, AMS 20]
theorem kourovka_1_87 :
    ∀ (K : Type) [Field K] (n : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
      GroupIdentities.HasFiniteBasisOfIdentities H := by
  sorry

/--
Do the identities of every matrix group over a field of characteristic $0$ have a finite basis?

This is the special case singled out in the Notebook.
-/
@[category research open, question, AMS 20]
theorem kourovka_1_87.variants.charZero :
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ)
      (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
      GroupIdentities.HasFiniteBasisOfIdentities H := by
  sorry

end Kourovka.«1.87»
