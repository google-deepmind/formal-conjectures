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
# Strong cosmic censorship conjecture

The spatially compact vacuum case of strong cosmic censorship, with genericity taken
to mean open and dense in the relative smooth topology of the initial data and
inextendibility understood for $C^2$ Lorentzian metrics.

* H. Ringström, [Cosmic Censorship for Gowdy Spacetimes](https://doi.org/10.12942/lrr-2010-2),
  Conjecture 1 and Section 4.2.
-/

@[expose] public section

namespace StrongCosmicCensorship

open LorentzianGeometry
open scoped Manifold ContDiff

universe u

/-- On any compact, connected smooth three-manifold, an open dense set of smooth vacuum
initial data has a maximal globally hyperbolic development that is $C^2$-inextendible
as a Lorentzian manifold. -/
@[category research open, AMS 53 83]
theorem compact_vacuum (X : Type u) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace Space X] [IsManifold spaceModel ∞ X] :
    letI := VacuumInitialData.smoothTopology X
    ∃ G : Set (VacuumInitialData X), IsOpen G ∧ Dense G ∧
      ∀ D ∈ G, ∃ M : VacuumDevelopment D, M.IsMaximal ∧ M.IsC2Inextendible := by
  sorry

end StrongCosmicCensorship
