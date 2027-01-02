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
# Kourovka Problem 17.48

E. Jaligot asked whether the free product of two groups whose first-order theories are
stable must itself have a stable first-order theory.

Stability is understood in the language of groups, with multiplication, inversion and
the identity, via Shelah's order property.

*References:*
* E. Jaligot, The Kourovka Notebook, Problem 17.48.
* A. Neman, Stability and bounded balls of free products, Comm. Algebra 38 (2010).
*-/

@[expose] public section

namespace Kourovka.«17.48»

open FirstOrder FirstOrder.Language

/-- Function symbols of the language of groups. -/
inductive GroupFunc : ℕ → Type
  | mul : GroupFunc 2
  | inv : GroupFunc 1
  | one : GroupFunc 0
  deriving DecidableEq

/-- The first-order language of groups. -/
def Language.group : Language :=
  { Functions := GroupFunc
    Relations := fun _ => Empty }

/-- The language-of-groups structure coming from a group. -/
@[instance_reducible]
def groupStructure (G : Type*) [Group G] : Language.group.Structure G where
  funMap := fun {_n} f =>
    match f with
    | .mul => fun x => x 0 * x 1
    | .inv => fun x => (x 0)⁻¹
    | .one => fun _ => 1
  RelMap := fun {_n} r => Empty.elim r

/-- A group has stable first-order theory in the language of groups. -/
def IsStableGroup (G : Type*) [Group G] : Prop :=
  let := groupStructure G
  Language.group.IsStableStructure G

/-- Every finite group is stable. -/
@[category test, AMS 3 20]
theorem isStableGroup_of_finite (G : Type*) [Group G] [Finite G] : IsStableGroup G := by
  let := groupStructure G
  exact Language.isStableStructure_of_finite Language.group G

/-- The trivial group is stable. -/
@[category test, AMS 3 20]
theorem isStableGroup_punit : IsStableGroup PUnit :=
  isStableGroup_of_finite PUnit

/-- Stability is preserved by group isomorphism. -/
@[category test, AMS 3 20]
theorem isStableGroup_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsStableGroup G) : IsStableGroup H := by
  let := groupStructure G
  let := groupStructure H
  let g : G ≃[Language.group] H :=
    { e with
      map_fun' := by
        intro n f x
        cases f
        · change e (x 0 * x 1) = e (x 0) * e (x 1)
          exact map_mul e (x 0) (x 1)
        · change e ((x 0)⁻¹) = (e (x 0))⁻¹
          exact map_inv e (x 0)
        · change e 1 = 1
          exact map_one e
      map_rel' := by
        intro n r
        exact Empty.elim r }
  exact (Language.Equiv.isStableStructure_iff g).mp hG

/-- The free product of two finite groups need not be finite, but each factor is stable. -/
@[category test, AMS 3 20]
theorem isStableGroup_zmod_two : IsStableGroup (Multiplicative (ZMod 2)) :=
  isStableGroup_of_finite _

/--
**Kourovka Problem 17.48.**

If `G` and `H` are groups with stable first-order theories, is the free product of `G` and `H`
also stable?
-/
@[category research open, question, AMS 3 20]
theorem kourovka_17_48 :
    ∀ (G H : Type) [Group G] [Group H],
      IsStableGroup G → IsStableGroup H → IsStableGroup (Monoid.Coprod G H) := by
  sorry

end Kourovka.«17.48»
