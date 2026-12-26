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
# Problem 7.21

by F. B. Cannonito

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 7.21.
-/

@[expose] public section

namespace Kourovka.«7.21»

/-- A finite word in generators indexed by natural numbers and their inverses. A letter
$(i, \mathrm{true})$ denotes the generator $x_i$, and $(i, \mathrm{false})$ denotes $x_i^{-1}$. -/
abbrev Word := List (ℕ × Bool)

/-- A finite presentation, given by the number of generators and a finite list of relators. -/
abbrev Presentation := ℕ × List Word

/-- Every letter occurring in the presentation refers to one of its generators. -/
def IsValid (P : Presentation) : Prop :=
  ∀ r ∈ P.2, ∀ x ∈ r, x.1 < P.1

/-- Interpret a coded word in the free group on $n$ generators. Letters with an index at least
$n$ are interpreted as $1$; such letters do not occur in valid presentations. -/
def decode (n : ℕ) (w : Word) : FreeGroup (Fin n) :=
  (w.map fun x =>
    let g : FreeGroup (Fin n) :=
      if h : x.1 < n then FreeGroup.of ⟨x.1, h⟩ else 1
    if x.2 then g else g⁻¹).prod

/-- The group defined by a finite presentation. -/
abbrev Presented (P : Presentation) : Type :=
  PresentedGroup {w : FreeGroup (Fin P.1) | ∃ r ∈ P.2, decode P.1 r = w}

/--
Is there an algorithm which decides if an arbitrary finitely presented solvable group is
metabelian?

The input is a valid finite presentation of a solvable group. The algorithm is a partial
computable function that must terminate and give the correct answer on every such input; no
condition is imposed on other inputs. A group is metabelian when its second derived subgroup is
trivial.
-/
@[category research open, question, AMS 3 20 68]
theorem kourovka_7_21 :
    ∃ f : Presentation →. Bool, Partrec f ∧
      ∀ P : Presentation, IsValid P → Group.IsSolvable (Presented P) →
        ∃ b : Bool, b ∈ f P ∧
          (b = true ↔ Subgroup.derivedSeries (Presented P) 2 = ⊥) := by
  sorry

/-- The empty presentation is valid. -/
@[category test, AMS 20]
theorem isValid_empty : IsValid (0, []) := by
  intro r hr
  simp at hr

end Kourovka.«7.21»
