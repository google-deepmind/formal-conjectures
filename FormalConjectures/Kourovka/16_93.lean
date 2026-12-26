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
# Problem 16.93

by V. Tolstykh

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.93.
-/

@[expose] public section

namespace Kourovka.«16.93»

open FirstOrder FirstOrder.Language

/-- The first-order language with a single binary operation, interpreted as group
multiplication. Inversion and the identity are definable from multiplication in a group. -/
def groupLanguage : Language :=
  ⟨fun n => { _u : Unit // n = 2 }, fun _ => Empty⟩

/-- The natural interpretation of the language of group multiplication on a group. -/
@[reducible] def groupStructure (G : Type*) [Group G] : groupLanguage.Structure G where
  funMap := fun {n} f xs =>
    let h : n = 2 := f.2
    xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩
  RelMap := fun f _ => Empty.elim f

/--
Is the group $\operatorname{Inn}(F_n)$ of inner automorphisms a first-order definable subgroup
of $\operatorname{Aut}(F_n)$, for every finite rank $n \ge 2$?

Definability is in the language of groups and without parameters, as in the related results of
Tolstykh. The defining formula may depend on $n$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_16_93 :
    ∀ n : ℕ, 2 ≤ n →
      letI := groupStructure (MulAut (FreeGroup (Fin n)))
      (∅ : Set (MulAut (FreeGroup (Fin n)))).Definable₁ groupLanguage
        ((MulAut.conj : FreeGroup (Fin n) →* MulAut (FreeGroup (Fin n))).range :
          Set (MulAut (FreeGroup (Fin n)))) := by
  sorry

/-- The whole automorphism group is first-order definable without parameters. -/
@[category test, AMS 3 20]
theorem definable_univ_aut (n : ℕ) :
    letI := groupStructure (MulAut (FreeGroup (Fin n)))
    (∅ : Set (MulAut (FreeGroup (Fin n)))).Definable₁ groupLanguage Set.univ := by
  let := groupStructure (MulAut (FreeGroup (Fin n)))
  unfold Set.Definable₁
  exact Set.definable_univ

end Kourovka.«16.93»
