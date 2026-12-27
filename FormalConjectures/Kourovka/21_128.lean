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
# Problem 21.128

by I. Soroko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.128.
-/

@[expose] public section

namespace Kourovka.«21.128»

/-- The Artin group $A[F_4]$ of spherical type $F_4$. -/
abbrev ArtinF4 : Type := ArtinTitsGroup.ofMatrix CoxeterMatrix.F₄

/-- The Artin group $A[H_4]$ of spherical type $H_4$. -/
abbrev ArtinH4 : Type := ArtinTitsGroup.ofMatrix CoxeterMatrix.H₄

/--
Are the Artin groups $A[F_4]$ and $A[H_4]$ of spherical types $F_4$ and $H_4$ commensurable?

The answer is negative. Ozols proved that no finite-index subgroup of the type $H_4$ Artin group
embeds in the type $F_4$ Artin group, so the two groups are not commensurable
([Ozols, *The Artin groups of types $F_4$ and $H_4$ are not commensurable*](https://hexagonmath.org/2612.07384v1)).
The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_128 : ¬ AreCommensurable ArtinF4 ArtinH4 := by
  sorry

/-- Commensurability of groups is reflexive. -/
@[category test, AMS 20]
theorem areCommensurable_refl (G : Type*) [Group G] : AreCommensurable G G :=
  ⟨⊤, ⊤, inferInstance, inferInstance, ⟨MulEquiv.subgroupCongr rfl⟩⟩

/-- Commensurability of groups is symmetric. -/
@[category test, AMS 20]
theorem AreCommensurable.symm {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : AreCommensurable G₁ G₂) : AreCommensurable G₂ G₁ := by
  obtain ⟨H₁, H₂, h₁, h₂, ⟨e⟩⟩ := h
  exact ⟨H₂, H₁, h₂, h₁, ⟨e.symm⟩⟩

end Kourovka.«21.128»
