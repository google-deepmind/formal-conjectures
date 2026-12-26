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
# Problem 13.7

by V. V. Belyaev

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.7.
-/

@[expose] public section

namespace Kourovka.«13.7»

/-- A group is *locally finite* if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

/-- A group is *linear* if it embeds into $\mathrm{GL}_m(K)$ for some field $K$ and some
positive integer $m$. -/
def IsLinear (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (m : ℕ), 0 < m ∧
    ∃ f : G →* GL (Fin m) K, Function.Injective f

/--
(B. Hartley). Is it true that a simple locally finite group containing a finite subgroup with
finite centralizer is linear?
-/
@[category research open, question, AMS 20]
theorem kourovka_13_7 :
    ∀ (G : Type) [Group G], IsSimpleGroup G → IsLocallyFiniteGroup G →
      (∃ H : Subgroup G, Finite H ∧ Finite (Subgroup.centralizer (H : Set G))) →
      IsLinear G := by
  sorry

/-- Every finite group is locally finite. -/
@[category test, AMS 20]
theorem isLocallyFiniteGroup_of_finite (G : Type*) [Group G] [Finite G] :
    IsLocallyFiniteGroup G := by
  intro H _
  infer_instance

end Kourovka.«13.7»
