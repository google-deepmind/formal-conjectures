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
# Conjecture 20.104

by E. I. Timoshenko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.104.
-/

@[expose] public section

namespace Kourovka.«20.104»

open FirstOrder Language

/-- The function symbols of the language of groups: multiplication, inversion and the identity. -/
inductive GroupFunc : ℕ → Type
  | mul : GroupFunc 2
  | inv : GroupFunc 1
  | one : GroupFunc 0
  deriving DecidableEq

/-- The first-order language of groups, with symbols for multiplication, inversion and the
identity. -/
def Language.group : Language :=
  { Functions := GroupFunc
    Relations := fun _ => Empty }

/-- The interpretation of the language of groups in a group. -/
instance instGroupStructure (G : Type) [Group G] : Language.group.Structure G where
  funMap := fun {n} f =>
    match n, f with
    | _, .mul => fun v => v 0 * v 1
    | _, .inv => fun v => (v 0)⁻¹
    | _, .one => fun _ => 1
  RelMap := fun {_} r => Empty.elim r

/-- The function symbols $\cdot$, ${}^{-1}$ and $1$ of the language of groups are encoded as
$0$, $1$ and $2$. -/
instance Language.group.encodableFunctions : Encodable (Σ n, Language.group.Functions n) :=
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

/-- The language of groups has no relation symbols, so its relation symbols are encodable. -/
instance Language.group.encodableRelations : Encodable (Σ n, Language.group.Relations n) :=
  ⟨fun r => Empty.elim r.2, fun _ => none, fun r => Empty.elim r.2⟩

/-- The universal theory of a group $G$ is decidable if some computable Boolean function on
$\mathbb{N}$ decides, on the Gödel number `Encodable.encode φ` of each universal sentence $φ$,
whether that sentence holds in $G$. -/
def UniversalTheoryDecidable (G : Type) [Group G] : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧
    ∀ φ : Language.group.Sentence, BoundedFormula.IsUniversal φ →
      (d (Encodable.encode φ) = true ↔ φ.Realize G)

/--
Suppose that a group $G$ is finitely generated and decomposable into a direct product
$G = G_1 \times G_2$.

Is it true that the elementary theory of $G$ is decidable if and only if the elementary theories
of the groups $G_1$ and $G_2$ are decidable?

This is Problem 20.104(a). An affirmative answer for almost soluble groups follows from work of
G. A. Noskov (1983).
-/
@[category research open, question, AMS 3 20]
theorem kourovka_20_104a :
    ∀ (G : Type) [Group G] [Group.FG G] (G₁ G₂ : Subgroup G) [G₁.Normal] [G₂.Normal],
      G₁ ⊓ G₂ = ⊥ → G₁ ⊔ G₂ = ⊤ →
        ((Language.group.completeTheory G).IsDecidable ↔
          (Language.group.completeTheory G₁).IsDecidable ∧
            (Language.group.completeTheory G₂).IsDecidable) := by
  sorry

/--
Suppose that a group $G$ is finitely generated and decomposable into a direct product
$G = G_1 \times G_2$.

Is it true that the universal theory of $G$ is decidable if and only if the universal theories
of the groups $G_1$ and $G_2$ are decidable?

This is Problem 20.104(b).
-/
@[category research open, question, AMS 3 20]
theorem kourovka_20_104b :
    ∀ (G : Type) [Group G] [Group.FG G] (G₁ G₂ : Subgroup G) [G₁.Normal] [G₂.Normal],
      G₁ ⊓ G₂ = ⊥ → G₁ ⊔ G₂ = ⊤ →
        (UniversalTheoryDecidable G ↔
          UniversalTheoryDecidable G₁ ∧ UniversalTheoryDecidable G₂) := by
  sorry

end Kourovka.«20.104»
