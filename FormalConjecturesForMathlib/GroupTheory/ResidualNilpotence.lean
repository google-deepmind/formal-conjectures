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

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

/-!
# Residual nilpotence and central extensions

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/-- A group is *residually nilpotent* if the intersection of its lower central series is trivial. -/
def IsResiduallyNilpotent (G : Type*) [Group G] : Prop :=
  ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n = ⊥

/--
$f : E \to G$ exhibits $E$ as a *central extension* of $G$: $f$ is surjective and its kernel is
contained in the centre of $E$.
-/
def IsCentralExtension {E G : Type*} [Group E] [Group G] (f : E →* G) : Prop :=
  Function.Surjective f ∧ f.ker ≤ Subgroup.center E
