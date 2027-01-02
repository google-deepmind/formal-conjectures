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

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# Barely transitive permutation groups

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 15.20–15.23.
-/

/-- A permutation group is *barely transitive* if it is infinite and transitive and every proper
subgroup has only finite orbits (Problem 15.20). -/
def IsBarelyTransitive {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  Infinite G ∧ MulAction.IsPretransitive G Ω ∧
    ∀ H : Subgroup G, H ≠ ⊤ → ∀ x : Ω, (MulAction.orbit H x).Finite
