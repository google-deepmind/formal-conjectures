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
# Problem 11.12

by A. V. Borovik

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.12.
-/

@[expose] public section

namespace Kourovka.«11.12»

/-- A group is *locally finite* if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

/-- A group is *linear* if it embeds into $\mathrm{GL}_m(K)$ for some field $K$ and some
positive integer $m$. -/
def IsLinear (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (m : ℕ), 0 < m ∧
    ∃ f : G →* GL (Fin m) K, Function.Injective f

/-- A group is *finitary linear* if it has a faithful representation on an infinite-dimensional
vector space $V$ over a field such that the image of $1 - h$ is finite-dimensional for every
element $h$. -/
def IsFinitaryLinear (H : Type*) [Group H] : Prop :=
  ∃ (K : Type) (_ : Field K) (V : Type) (_ : AddCommGroup V) (_ : Module K V),
    ¬ Module.Finite K V ∧
      ∃ ρ : Representation K H V, Function.Injective ρ ∧
        ∀ h : H, Module.Finite K (LinearMap.range (LinearMap.id - ρ h))

/--
(a) Suppose that $G$ is a simple locally finite group in which the centralizer of some element
is a linear group. Is $G$ itself a linear group?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_12.parts.i :
    ∀ (G : Type) [Group G], IsSimpleGroup G → IsLocallyFiniteGroup G →
      (∃ g : G, IsLinear (Subgroup.centralizer ({g} : Set G))) →
      IsLinear G := by
  sorry

/--
(b) Suppose that $G$ is a simple locally finite group in which the centralizer of some element
is a finitary linear group. Is $G$ itself a finitary linear group?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_12.parts.ii :
    ∀ (G : Type) [Group G], IsSimpleGroup G → IsLocallyFiniteGroup G →
      (∃ g : G, IsFinitaryLinear (Subgroup.centralizer ({g} : Set G))) →
      IsFinitaryLinear G := by
  sorry

/-- Every finite group is locally finite. -/
@[category test, AMS 20]
theorem isLocallyFiniteGroup_of_finite (G : Type*) [Group G] [Finite G] :
    IsLocallyFiniteGroup G := by
  intro H _
  infer_instance

end Kourovka.«11.12»
