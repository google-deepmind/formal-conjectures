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
# Problem 14.91

by G. Fernández–Alcober

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.91.
-/

@[expose] public section

namespace Kourovka.«14.91»

/-- A finite $p$-group $P$ of order $p^m$, with $m = 2n + e$ and $e \in \{0, 1\}$, has
*abundance* $a$ if its number of conjugacy classes is
$n(p^2 - 1) + p^e + a(p^2 - 1)(p - 1)$. This is the definition given in Problem 14.89. -/
def HasAbundance (p : ℕ) (P : Type*) [Group P] (a : ℕ) : Prop :=
  ∃ n e : ℕ, e ≤ 1 ∧ Nat.card P = p ^ (2 * n + e) ∧
    Nat.card (ConjClasses P) = n * (p ^ 2 - 1) + p ^ e + a * (p ^ 2 - 1) * (p - 1)

/--
Let $p$ be a fixed prime. Do there exist finite $p$-groups of abundance $a$ for any
$a \geqslant 0$?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_91 :
    ∀ p : ℕ, p.Prime → ∀ a : ℕ,
      ∃ (P : Type) (_ : Group P), Finite P ∧ IsPGroup p P ∧ HasAbundance p P a := by
  sorry

/-- For every prime $p$, the trivial group is a finite $p$-group of abundance $0$. -/
@[category test, AMS 20]
theorem exists_abundance_zero (p : ℕ) :
    ∃ (P : Type) (_ : Group P), Finite P ∧ IsPGroup p P ∧ HasAbundance p P 0 := by
  refine ⟨PUnit.{1}, inferInstance, inferInstance, ?_, 0, 0, by simp, by simp, ?_⟩
  · exact IsPGroup.of_subsingleton 0 _
  · have : Unique (ConjClasses PUnit.{1}) := by
      refine ⟨⟨ConjClasses.mk 1⟩, ?_⟩
      intro c
      refine Quotient.inductionOn c ?_
      intro x
      exact congrArg ConjClasses.mk (Subsingleton.elim _ _)
    simp

end Kourovka.«14.91»
