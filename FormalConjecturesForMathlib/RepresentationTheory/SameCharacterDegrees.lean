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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FDRep

/-!
# Irreducible characters and equality of character degrees

The irreducible complex characters of a group, and the relation that two groups have the same
irreducible character degrees with multiplicities.

*References:*
* [Kourovka] E. I. Khukhro and V. D. Mazurov (eds.), *The Kourovka Notebook*, Problems 11.8
  and 21.135.
  [arXiv:1401.0300](https://arxiv.org/abs/1401.0300v52)
-/

@[expose] public section

namespace Group

open CategoryTheory

/-- The irreducible complex characters of $G$, viewed as functions $G \to \mathbb{C}$. -/
def Irr₁ (G : Type) [Group G]: Set (G → ℂ)
  := {χ:  G → ℂ  | ∃ V :  FDRep ℂ G, Simple V ∧ χ = V.character }

/-- The irreducible complex characters of $G$ and $H$ have the same degrees, with multiplicities.
The bijection matches characters and preserves their values at the identity. -/
def SameDegrees (G : Type) [Group G] (H: Type) [Group H] :=
  ∃ bij: Irr₁ G ≃ Irr₁ H, ∀ χ : Irr₁ G, (bij χ).val 1 = χ.val 1

end Group
