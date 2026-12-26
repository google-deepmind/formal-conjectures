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
# Conjecture 21.69

by D. Kielak

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.69.
-/

@[expose] public section

namespace Kourovka.«21.69»

/-- Interpret a word in `ℕ × Bool` as an element of the free group on `Fin n`.
Pairs `(k, true)` and `(k, false)` represent the generator `k` and its inverse,
respectively. Indices `k ≥ n` are ignored. -/
def wordToFreeGroup (n : ℕ) : List (ℕ × Bool) → FreeGroup (Fin n)
  | [] => 1
  | (k, b) :: w =>
      (if h : k < n then
        (if b then FreeGroup.of ⟨k, h⟩ else (FreeGroup.of ⟨k, h⟩)⁻¹)
       else 1) * wordToFreeGroup n w

/-- Interpret a word in `Fin n × Bool` as an element of the free group on `Fin n`. -/
def listToFreeGroup {n : ℕ} : List (Fin n × Bool) → FreeGroup (Fin n)
  | [] => 1
  | (a, b) :: l =>
      (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * listToFreeGroup l

/-- The one-relator group with `n` generators and relator `w`. -/
abbrev oneRelatorGroup (n : ℕ) (w : List (ℕ × Bool)) : Type :=
  PresentedGroup ({wordToFreeGroup n w} : Set (FreeGroup (Fin n)))

/-- The canonical quotient map from the free group to the one-relator group. -/
noncomputable def presentedMk (n : ℕ) (w : List (ℕ × Bool)) :
    FreeGroup (Fin n) →* oneRelatorGroup n w :=
  QuotientGroup.mk'
    (Subgroup.normalClosure ({wordToFreeGroup n w} : Set (FreeGroup (Fin n))))

/-- The word length of an element of a one-relator group with respect to the
standard generating set. -/
noncomputable def wordLength (n : ℕ) (w : List (ℕ × Bool))
    (g : oneRelatorGroup n w) : ℕ :=
  sInf { k : ℕ | ∃ l : List (Fin n × Bool), l.length = k ∧
    presentedMk n w (listToFreeGroup l) = g }

/-- The word metric on a one-relator group with respect to the standard
generating set. -/
noncomputable def wordDist (n : ℕ) (w : List (ℕ × Bool))
    (x y : oneRelatorGroup n w) : ℕ :=
  wordLength n w (x⁻¹ * y)

/-- Gromov hyperbolicity of a one-relator group, expressed by the four-point
condition for its word metric. -/
def IsGromovHyperbolic (n : ℕ) (w : List (ℕ × Bool)) : Prop :=
  ∃ δ : ℕ, ∀ x y z t : oneRelatorGroup n w,
    wordDist n w x y + wordDist n w z t ≤
      max (wordDist n w x z + wordDist n w y t)
          (wordDist n w x t + wordDist n w y z) + δ

/--
Is there an algorithm deciding if a given one-relator group is hyperbolic?

A one-relator presentation is encoded as a pair $(n, w)$ consisting of the number of generators
$n \in \mathbb{N}$ and a relator word $w$, and hyperbolicity is Gromov hyperbolicity of the
resulting one-relator group.
-/
@[category research open, AMS 3 20]
theorem kourovka_21_69 :
    ComputablePred (fun p : ℕ × List (ℕ × Bool) => IsGromovHyperbolic p.1 p.2) := by
  sorry

end Kourovka.«21.69»
