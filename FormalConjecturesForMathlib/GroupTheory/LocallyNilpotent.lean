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
public import FormalConjecturesUtil.Attributes.Basic
public meta import FormalConjecturesUtil.Attributes.AMS

@[expose] public section

/-!
# Locally nilpotent groups

This file defines locally nilpotent groups (`IsLocallyNilpotent`) as groups in which every finitely
generated subgroup is nilpotent, and records that every nilpotent group is locally nilpotent
(`isLocallyNilpotent_of_isNilpotent`).

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/-- A group is *locally nilpotent* if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/-- Every nilpotent group is locally nilpotent. -/
@[category test, AMS 20]
theorem isLocallyNilpotent_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsLocallyNilpotent G := by
  intro H _
  infer_instance
