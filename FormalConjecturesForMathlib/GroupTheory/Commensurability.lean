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

public import Mathlib

@[expose] public section

/-!
# Commensurability of groups

This file defines commensurability of groups (`AreCommensurable`): two groups are commensurable if
they have isomorphic subgroups of finite index.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/--
Two groups $G_1$ and $G_2$ are *commensurable* if there exist finite-index subgroups
$H_1 \leqslant G_1$ and $H_2 \leqslant G_2$ with $H_1 \cong H_2$.
-/
def AreCommensurable (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Prop :=
  ∃ (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
    H₁.FiniteIndex ∧ H₂.FiniteIndex ∧ Nonempty (H₁ ≃* H₂)
