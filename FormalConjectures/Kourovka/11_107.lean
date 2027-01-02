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
# Problem 11.107

by R. Phillips

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.107.
-/

@[expose] public section

namespace Kourovka.«11.107»

/-- A group is *locally finite* if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

/-- A group is *linear* if it embeds into $\mathrm{GL}_m(K)$ for some field $K$ and some
positive integer $m$. -/
def IsLinear (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (m : ℕ), 0 < m ∧
    ∃ f : G →* GL (Fin m) K, Function.Injective f

/--
Is there a non-linear locally finite simple group each of whose proper subgroups is residually
finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_107 :
    ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ IsLocallyFiniteGroup G ∧
      ¬ IsLinear G ∧
      ∀ H : Subgroup G, H ≠ ⊤ → Group.ResiduallyFinite H := by
  sorry

/-- Every finite subgroup of a group is residually finite. -/
@[category test, AMS 20]
theorem residuallyFinite_of_finite_subgroup {G : Type*} [Group G] (H : Subgroup G) [Finite H] :
    Group.ResiduallyFinite H := by
  infer_instance

end Kourovka.«11.107»
