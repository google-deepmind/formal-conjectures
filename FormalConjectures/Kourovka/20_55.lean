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
# Problem 20.55

by S. Mattarei

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.55.
-/

@[expose] public section

namespace Kourovka.«20.55»

open CategoryTheory

/--
The set of irreducible complex characters of $G$, each viewed as a function on the conjugacy
classes of $G$ (via a choice of representative).
-/
noncomputable def irrChars (G : Type) [Group G] : Set (ConjClasses G → ℂ) :=
  {f | ∃ V : FDRep ℂ G, Simple V ∧ ∀ c : ConjClasses G, f c = V.character c.out}

/--
Two finite groups have identical character tables if there is a bijection between their
conjugacy classes that matches their irreducible characters.
-/
def SameCharacterTable (G H : Type) [Group G] [Group H] : Prop :=
  ∃ e : ConjClasses G ≃ ConjClasses H,
    ∀ f : ConjClasses H → ℂ, f ∈ irrChars H ↔ (fun c ↦ f (e c)) ∈ irrChars G

/--
Are there soluble finite groups $G$ and $H$, of derived lengths $2$ and $4$ and having
identical character tables?

Pairs of nonisomorphic soluble finite groups with identical character tables and with derived
lengths $n$ and $n + 1$ for any $n \geqslant 2$ were constructed by Mattarei (J. Algebra, 175
(1995) 157–178).
-/
@[category research open, question, AMS 20]
theorem kourovka_20_55 :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      Group.derivedLength G = 2 ∧ Group.derivedLength H = 4 ∧ SameCharacterTable G H := by
  sorry

/-- Every finite group has the same character table as itself. -/
@[category test, AMS 20]
theorem sameCharacterTable_refl (G : Type) [Group G] : SameCharacterTable G G :=
  ⟨Equiv.refl _, fun _ ↦ Iff.rfl⟩

/-- Having identical character tables is symmetric. -/
@[category test, AMS 20]
theorem sameCharacterTable_symm {G H : Type} [Group G] [Group H]
    (h : SameCharacterTable G H) : SameCharacterTable H G := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun f ↦ ?_⟩
  have := he (fun c ↦ f (e.symm c))
  simpa using this.symm

end Kourovka.«20.55»
