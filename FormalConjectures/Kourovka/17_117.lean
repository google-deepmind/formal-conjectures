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
# Kourovka Problem 17.117

O. Kharlampovich asked whether the elementary theory of the free product of two groups is
decidable whenever the elementary theories of the two groups are decidable.

The theories are taken in the language of groups, with multiplication, inversion and the
identity. Decidability means that the set of sentences true in the group is recursive.

*References:*
* O. Kharlampovich, The Kourovka Notebook, Problem 17.117.
-/

@[expose] public section

namespace Kourovka.«17.117»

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

/-- An encoding of the function symbols of the language of groups. -/
def groupFuncEquiv : (Σ n, GroupFunc n) ≃ Fin 3 where
  toFun := fun ⟨_, f⟩ =>
    match f with
    | .mul => 0
    | .inv => 1
    | .one => 2
  invFun := fun i =>
    if i = 0 then ⟨2, .mul⟩ else if i = 1 then ⟨1, .inv⟩ else ⟨0, .one⟩
  left_inv := by
    rintro ⟨n, f⟩
    cases f <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

instance : Encodable (Σ n, Language.group.Functions n) :=
  Encodable.ofEquiv (Fin 3) groupFuncEquiv

instance : Encodable (Σ n, Language.group.Relations n) :=
  Encodable.ofEquiv Empty
    { toFun := fun x => Empty.elim x.2
      invFun := fun e => Empty.elim e
      left_inv := fun x => Empty.elim x.2
      right_inv := fun e => Empty.elim e }

/-- The elementary theory of `G` in the language of groups is decidable. -/
def HasDecidableTheory (G : Type*) [Group G] : Prop :=
  letI := groupStructure G
  (Language.group.completeTheory G).IsDecidable

/--
**Kourovka 17.117.**

If the elementary theories of groups `A` and `B` are decidable, must the elementary theory of
their free product be decidable?
-/
@[category research open, question, AMS 3 20]
theorem kourovka_17_117 :
    ∀ (A B : Type) (_ : Group A) (_ : Group B),
      HasDecidableTheory A → HasDecidableTheory B →
        HasDecidableTheory (Monoid.Coprod A B) := by
  sorry

/-- Multiplication in the language of groups is the group multiplication. -/
@[category test, AMS 20]
theorem funMap_mul (G : Type*) [Group G] (x : Fin 2 → G) :
    letI := groupStructure G
    Structure.funMap (L := Language.group) GroupFunc.mul x = x 0 * x 1 :=
  rfl

/-- Inversion in the language of groups is the group inversion. -/
@[category test, AMS 20]
theorem funMap_inv (G : Type*) [Group G] (x : Fin 1 → G) :
    letI := groupStructure G
    Structure.funMap (L := Language.group) GroupFunc.inv x = (x 0)⁻¹ :=
  rfl

/-- The identity symbol in the language of groups is the identity element. -/
@[category test, AMS 20]
theorem funMap_one (G : Type*) [Group G] (x : Fin 0 → G) :
    letI := groupStructure G
    Structure.funMap (L := Language.group) GroupFunc.one x = 1 :=
  rfl

/-- The free product is unchanged, up to swapping the factors, when the factors are swapped. -/
@[category test, AMS 20]
theorem coprod_comm_nonempty (A B : Type) [Group A] [Group B] :
    Nonempty (Monoid.Coprod A B ≃* Monoid.Coprod B A) :=
  ⟨MulEquiv.coprodComm A B⟩

end Kourovka.«17.117»
