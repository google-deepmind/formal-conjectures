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
# Problem 1.28 (Universal theory of free nilpotent groups)

by M. I. Kargapolov

Describe the universal theory of a free nilpotent group.

The universal theory of a group is the set of universal first-order sentences in the language of
groups $(\cdot, {}^{-1}, 1)$ that hold in the group. The free nilpotent group of class $c$ on a
set $X$ is $F(X)/\gamma_{c+1}(F(X))$, where $F(X)$ is the free group on $X$ and
$\gamma_{c+1}$ is the $(c+1)$-st term of the lower central series. The statement covers every
set $X$ and every class $c$; for $c = 1$ the group is the free abelian group on $X$.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51)
-/

@[expose] public section

namespace Kourovka.«1.28»

open FirstOrder FirstOrder.Language

/-- The function symbols of the language of groups: multiplication, inversion and the
identity. -/
inductive GroupFunc : ℕ → Type
  | mul : GroupFunc 2
  | inv : GroupFunc 1
  | one : GroupFunc 0

/-- The first-order language of groups, with function symbols $\cdot$, ${}^{-1}$, $1$ and no
relation symbols. -/
def groupLanguage : Language :=
  { Functions := GroupFunc
    Relations := fun _ => Empty }
  deriving Language.IsAlgebraic

/-- A group interprets the symbols of the language of groups by its operations. -/
instance groupStructure (G : Type*) [Group G] : groupLanguage.Structure G where
  funMap {n} f :=
    match n, f with
    | _, .mul => fun x => x 0 * x 1
    | _, .inv => fun x => (x 0)⁻¹
    | _, .one => fun _ => 1
  RelMap r := Empty.elim r

/-- The free nilpotent group of class $c$ on the set $X$: the quotient of the free group on $X$
by the term $\gamma_{c+1}$ of its lower central series. Mathlib indexes this term as
`(⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c`. -/
abbrev FreeNilpotentGroup (X : Type) (c : ℕ) : Type :=
  FreeGroup X ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c

/-- The universal theory of a group $G$: the universal sentences of the language of groups that
hold in $G$. -/
def universalTheory (G : Type*) [Group G] : groupLanguage.Theory :=
  {φ | BoundedFormula.IsUniversal φ ∧ G ⊨ φ}

def kourovka_1_28.answer : Type → ℕ → groupLanguage.Theory := sorry

/-- Describe the universal theory of the free nilpotent group of class $c$ on the set $X$. -/
@[category research open, question value, AMS 3 20]
theorem kourovka_1_28 (X : Type) (c : ℕ) :
    universalTheory (FreeNilpotentGroup X c) = kourovka_1_28.answer X c := by
  sorry

/-- The term $\gamma_{c+1}$ of the lower central series of a free nilpotent group of class
$c$ is trivial. -/
@[category test, AMS 20]
theorem lowerCentralSeries_freeNilpotentGroup (X : Type) (c : ℕ) :
    (⊤ : Subgroup (FreeNilpotentGroup X c)).lowerCentralSeries c = ⊥ := by
  have h := Subgroup.map_lowerCentralSeries ⊤
    (QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries c)) c
  rwa [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _),
    QuotientGroup.map_mk'_self, eq_comm] at h

end Kourovka.«1.28»
