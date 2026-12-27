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
public import FormalConjecturesForMathlib.GroupTheory.LocallyFinite

@[expose] public section

/-!
# Hypercentral groups

This file defines the transfinite upper central series (`upperCentralSeriesOrd`) and hypercentral
groups (`IsHypercentral`). Locally finite groups (`IsLocallyFiniteGroup`) are defined in
`FormalConjecturesForMathlib.GroupTheory.LocallyFinite`, which this file imports.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/-- The transfinite upper central series, including unions at limit ordinals. -/
noncomputable def upperCentralSeriesOrd (G : Type*) [Group G] (o : Ordinal) :
    Σ' H : Subgroup G, H.Characteristic :=
  o.limitRecOn
    ⟨⊥, inferInstance⟩
    (fun _ ih =>
      let _ := ih.2
      ⟨Subgroup.upperCentralSeriesStep ih.1, inferInstance⟩)
    (fun o _ ih =>
      have : ∀ β : Set.Iio o, ((ih β.1 β.2).1).Characteristic := fun β => (ih β.1 β.2).2
      ⟨⨆ β : Set.Iio o, (ih β.1 β.2).1, inferInstance⟩)

/-- A group is *hypercentral* if some term of its transfinite upper central series is the whole
group. -/
def IsHypercentral (G : Type*) [Group G] : Prop :=
  ∃ o : Ordinal.{0}, (upperCentralSeriesOrd G o).1 = ⊤
