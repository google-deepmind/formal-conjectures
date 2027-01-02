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

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sizes of conjugacy classes

The set of sizes of the conjugacy classes of a group.

*References:*
* [Va26] A. V. Vasil'ev, *Arithmetic invariants for finite simple and related groups*.
  [arXiv:2608.12783](https://arxiv.org/abs/2608.12783)
-/

@[expose] public section

namespace Group

/-- The set of sizes of conjugacy classes of a group. -/
def conjClassSizes (G : Type*) [Group G] : Set ℕ :=
  {n | ∃ g : G, n = Nat.card (ConjClasses.mk g).carrier}

end Group
