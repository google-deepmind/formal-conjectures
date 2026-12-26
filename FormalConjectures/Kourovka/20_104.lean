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

/-- Encoding of the symbols occurring in the list encoding of a term of the language of groups
by natural numbers: a variable $i$ is encoded by $10 + i$, and the symbols $\cdot$, ${}^{-1}$
and $1$ by $1$, $2$ and $3$. -/
def encodeTermSymbol {α : Type} (e : α → ℕ) :
    α ⊕ (Σ i, Language.group.Functions i) → ℕ
  | .inl a => 10 + e a
  | .inr ⟨_, .mul⟩ => 1
  | .inr ⟨_, .inv⟩ => 2
  | .inr ⟨_, .one⟩ => 3

/-- Encoding of the symbols occurring in the list encoding of a bounded formula of the language
of groups by natural numbers. Variables are encoded as for terms, and the codes $0$, $4$, $5$
and $6$ stand for $\bot$, $=$, $\to$ and $\forall$. -/
def encodeFormulaSymbol {α : Type} (e : α → ℕ) :
    (Σ k, Language.group.Term (α ⊕ Fin k)) ⊕ ((Σ n, Language.group.Relations n) ⊕ ℕ) → List ℕ
  | .inl ⟨_, t⟩ => t.listEncode.map (encodeTermSymbol (Sum.elim e (fun i => i.val)))
  | .inr (.inl ⟨_, R⟩) => Empty.elim R
  | .inr (.inr 0) => [5]
  | .inr (.inr 1) => [6]
  | .inr (.inr _) => [0]

/-- Encoding of a sentence of the language of groups as a list of natural numbers, obtained from
its list encoding. -/
def encodeSentence (φ : Language.group.Sentence) : List ℕ :=
  (φ.listEncode.flatMap (encodeFormulaSymbol Empty.elim))

/-- The elementary theory of a group $G$ is decidable if some computable Boolean function on lists
of natural numbers decides, on the encoding of each sentence, whether that sentence holds in
$G$. -/
def ElementaryTheoryDecidable (G : Type) [Group G] : Prop :=
  ∃ d : List ℕ → Bool, Computable d ∧
    ∀ φ : Language.group.Sentence, d (encodeSentence φ) = true ↔ φ.Realize G

/-- The universal theory of a group $G$ is decidable if some computable Boolean function on lists
of natural numbers decides, on the encoding of each universal sentence, whether that sentence
holds in $G$. -/
def UniversalTheoryDecidable (G : Type) [Group G] : Prop :=
  ∃ d : List ℕ → Bool, Computable d ∧
    ∀ φ : Language.group.Sentence, BoundedFormula.IsUniversal φ →
      (d (encodeSentence φ) = true ↔ φ.Realize G)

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
        (ElementaryTheoryDecidable G ↔
          ElementaryTheoryDecidable G₁ ∧ ElementaryTheoryDecidable G₂) := by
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
