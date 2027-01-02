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
# Problem 12.100

by P. V. Shumyatsky

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.100.
-/

@[expose] public section

namespace Kourovka.«12.100»

/--
Is every periodic group with a regular automorphism of order $4$ locally finite?

An automorphism is regular if it fixes only the identity element. A group is locally finite if
every finitely generated subgroup is finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_12_100 :
    ∀ (G : Type) [Group G], IsMulTorsion G →
      ∀ φ : MulAut G, orderOf φ = 4 → (∀ g : G, φ g = g → g = 1) →
        ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) := by
  sorry

/-- Every finite group is locally finite. -/
@[category test, AMS 20]
theorem finite_subgroup_of_finite {G : Type*} [Group G] [Finite G] (s : Finset G) :
    Finite (Subgroup.closure (s : Set G)) := by
  infer_instance

end Kourovka.«12.100»
