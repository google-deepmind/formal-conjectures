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

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Data.Set.Basic

/-!
# Primitive sets in a commutative monoid

A set is primitive if no two of its elements divide each other unless they are associated: it is an
antichain for divisibility up to units. Erdős problem 1196 asks about primitive sets of integers
lying above a bound.

This is the set-level notion. It is distinct from the element-level `Set.IsPrimitive` in
`FormalConjecturesForMathlib/NumberTheory/Primitive.lean`, which says that a natural number is
primitive in a set of natural numbers.

## Main definitions

* `Set.IsPrimitiveSet`

## Main results

* `Set.isPrimitiveSet_iff`: the definition, unfolded.
* `Set.isPrimitiveSet_empty` and `Set.isPrimitiveSet_singleton`: the basic examples.
* `Set.IsPrimitiveSet.mono`: a subset of a primitive set is primitive.
* `Set.IsPrimitiveSet.associated_of_dvd`: what primitivity gives from a divisibility.
-/

@[expose] public section

namespace Set

variable {M : Type*} [CommMonoid M] {A B : Set M} {x y : M}

/-- A set `A` in a commutative monoid is primitive if no element of `A` divides another element of
`A` unless the two are associated. -/
def IsPrimitiveSet (A : Set M) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ∣ y → Associated x y

theorem isPrimitiveSet_iff :
    IsPrimitiveSet A ↔ ∀ x ∈ A, ∀ y ∈ A, x ∣ y → Associated x y :=
  Iff.rfl

theorem isPrimitiveSet_empty : IsPrimitiveSet (∅ : Set M) := by
  intro x hx
  exact hx.elim

theorem isPrimitiveSet_singleton (x : M) : IsPrimitiveSet ({x} : Set M) := by
  intro a ha b hb _
  have ha' : a = x := ha
  have hb' : b = x := hb
  rw [ha', hb']

theorem IsPrimitiveSet.mono (h : IsPrimitiveSet A) (hBA : B ⊆ A) : IsPrimitiveSet B :=
  fun x hx y hy hxy => h x (hBA hx) y (hBA hy) hxy

theorem IsPrimitiveSet.associated_of_dvd (h : IsPrimitiveSet A) (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ∣ y) : Associated x y :=
  h x hx y hy hxy

theorem IsPrimitiveSet.not_dvd_of_not_associated (h : IsPrimitiveSet A) (hx : x ∈ A)
    (hy : y ∈ A) (hxy : ¬ Associated x y) : ¬ x ∣ y :=
  fun hd => hxy (h x hx y hy hd)

end Set
