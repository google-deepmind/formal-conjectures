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

/-- The one-relator group with `n` generators and relator `w`. -/
abbrev oneRelatorGroup (n : ℕ) (w : List (ℕ × Bool)) : Type :=
  PresentedGroup ({wordToFreeGroup n w} : Set (FreeGroup (Fin n)))

/--
Is there an algorithm deciding if a given one-relator group is hyperbolic?

A one-relator presentation is encoded as a pair $(n, w)$ consisting of the number of generators
$n \in \mathbb{N}$ and a relator word $w$, and hyperbolicity is Gromov hyperbolicity of the
resulting one-relator group, expressed by the shared predicate
`Group.IsHyperbolic`.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_69 :
    ComputablePred (fun p : ℕ × List (ℕ × Bool) =>
      Group.IsHyperbolic (oneRelatorGroup p.1 p.2)) := by
  sorry

end Kourovka.«21.69»
