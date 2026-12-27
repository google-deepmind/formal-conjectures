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
# Problem 18.35

by A. Gaglione, D. Spellman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.35.
-/

@[expose] public section

namespace Kourovka.«18.35»

/-- The free metabelian group of rank $2$: the free group on two generators modulo its second
derived subgroup. -/
abbrev FreeMetabelian : Type :=
  FreeGroup (Fin 2) ⧸ Subgroup.derivedSeries (FreeGroup (Fin 2)) 2

/-- A family of homomorphisms is separating if every nontrivial element is sent to a nontrivial
element by some member of the family. -/
def IsSeparating {A B : Type*} [Group A] [Group B] (F : Set (A →* B)) : Prop :=
  ∀ a : A, a ≠ 1 → ∃ f ∈ F, f a ≠ 1

/-- A family of homomorphisms is discriminating if any finitely many nontrivial elements are
simultaneously sent to nontrivial elements by a single member of the family. -/
def IsDiscriminating {A B : Type*} [Group A] [Group B] (F : Set (A →* B)) : Prop :=
  ∀ S : Finset A, (∀ a ∈ S, a ≠ 1) → ∃ f ∈ F, ∀ a ∈ S, f a ≠ 1

/--
Let $G$ be the free metabelian group of rank $2$, and let $T$ be a metabelian group in which the
centralizer of every nontrivial element is abelian. If $T$ admits a separating family of
surjective homomorphisms $T \to G$, must it also admit a discriminating family of surjective
homomorphisms $T \to G$?

A positive answer would give a metabelian analogue of a classical theorem of B. Baumslag.

The separating family is required to be nonempty. Otherwise the trivial group would satisfy the
separating hypothesis through the empty family, while the empty family is not discriminating,
since discriminating the empty set of elements would still require a surjection onto the
nontrivial free metabelian group of rank two.

The answer is no: there is a countable nontrivial metabelian group $T$ in which the centralizer
of every nontrivial element is abelian, such that every nontrivial element of $T$ survives in
some surjective homomorphism from $T$ to $G$, but every surjective homomorphism from $T$ to $G$
kills one of two fixed nontrivial elements
([C. Ozols, *Separation and discrimination by surjections onto the free metabelian group of
rank two*, Hexagon 2612.08906](https://hexagonmath.org/2612.08906)). The negative answer has
been checked in Lean 4.
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_35 :
    ¬ ∀ (T : Type) (_ : Group T), Subgroup.derivedSeries T 2 = ⊥ →
      (∀ t : T, t ≠ 1 → IsMulCommutative (Subgroup.centralizer ({t} : Set T))) →
      (∃ F : Set (T →* FreeMetabelian),
        F.Nonempty ∧ (∀ f ∈ F, Function.Surjective f) ∧ IsSeparating F) →
      ∃ F : Set (T →* FreeMetabelian), (∀ f ∈ F, Function.Surjective f) ∧
        IsDiscriminating F := by
  sorry

end Kourovka.«18.35»
