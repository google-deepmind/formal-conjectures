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
# Problem 1.27 (Universal theory of free groups)

by M. I. Kargapolov

Describe the universal theory of free groups.

The universal theory of a class of groups is the set of universal first-order sentences in the
language of groups $(\cdot, {}^{-1}, 1)$ that hold in every group of the class. A universal
sentence that holds in a group holds in all its subgroups. If it fails in a free group, it fails
at finitely many elements. By the Nielsen–Schreier theorem these generate a free group of finite
rank, which embeds in the free group $F_2$ of rank $2$. So the universal theory of all free
groups, including the trivial group and $\mathbb{Z}$, is the universal theory of $F_2$.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51)
- G. S. Makanin, *Decidability of the universal and positive theories of a free group*,
  Izv. Akad. Nauk SSSR Ser. Mat. **48** (1984), no. 4, 735–749;
  English transl. Math. USSR-Izv. **25** (1985), 75–88.
-/

@[expose] public section

namespace Kourovka.«1.27»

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

/-- The universal theory of free groups: the universal sentences of the language of groups that
hold in the free group on every set of generators. -/
def universalTheoryFreeGroups : groupLanguage.Theory :=
  {φ | BoundedFormula.IsUniversal φ ∧ ∀ X : Type, FreeGroup X ⊨ φ}

def kourovka_1_27.answer : groupLanguage.Theory := sorry

/-- Describe the universal theory of free groups. -/
@[category research open, question value, AMS 3 20]
theorem kourovka_1_27 : universalTheoryFreeGroups = kourovka_1_27.answer := by
  sorry

/-- The symbols $\cdot$, ${}^{-1}$, $1$ of the language of groups are encoded as $0$, $1$,
$2$. -/
instance groupLanguage.encodableFunctions : Encodable (Σ n, groupLanguage.Functions n) :=
  Encodable.ofLeftInjection
    (fun f => match f with
      | ⟨_, .mul⟩ => 0
      | ⟨_, .inv⟩ => 1
      | ⟨_, .one⟩ => 2)
    (fun n => match n with
      | 0 => some ⟨2, GroupFunc.mul⟩
      | 1 => some ⟨1, GroupFunc.inv⟩
      | 2 => some ⟨0, GroupFunc.one⟩
      | _ => none)
    (fun f => by rcases f with ⟨_, f⟩; cases f <;> rfl)

/-- **Makanin's theorem.** The universal theory of free groups is decidable: an algorithm decides
whether a sentence is universal and holds in every free group. -/
@[category research solved, AMS 3 20]
theorem kourovka_1_27.variants.makanin : universalTheoryFreeGroups.IsRecursive := by
  sorry

/-- The multiplication symbol of the language of groups. -/
abbrev mulFunc : groupLanguage.Functions 2 := GroupFunc.mul

/-- The sentence $\forall x\, \forall y,\ x y = y x$ of the language of groups. -/
def commSentence : groupLanguage.Sentence :=
  ∀' ∀' (mulFunc.apply₂ &0 &1 =' mulFunc.apply₂ &1 &0)

/-- Free groups are not all abelian, so commutativity is not in their universal theory. -/
@[category test, AMS 3 20]
theorem commSentence_not_mem : commSentence ∉ universalTheoryFreeGroups := by
  rintro ⟨-, h⟩
  have h2 := h Bool
  simp only [commSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, Term.realize_functions_apply₂] at h2
  exact absurd (h2 (FreeGroup.of true) (FreeGroup.of false)) (by decide)

end Kourovka.«1.27»
