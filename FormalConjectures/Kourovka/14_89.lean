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
# Problem 14.89

by G. Fernández–Alcober

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.89.
-/

@[expose] public section

namespace Kourovka.«14.89»

/-- A finite $p$-group $P$ of order $p^m$, with $m = 2n + e$ and $e \in \{0, 1\}$, has
*abundance* $a$ if its number of conjugacy classes is
$n(p^2 - 1) + p^e + a(p^2 - 1)(p - 1)$. -/
def HasAbundance (p : ℕ) (P : Type*) [Group P] (a : ℕ) : Prop :=
  ∃ n e : ℕ, e ≤ 1 ∧ Nat.card P = p ^ (2 * n + e) ∧
    Nat.card (ConjClasses P) = n * (p ^ 2 - 1) + p ^ e + a * (p ^ 2 - 1) * (p - 1)

/--
(a) Let $P$ be a finite $p$-group of abundance $a$. Is there a bound for the coclass of $P$ which
depends only on $a$?

The group $P$ has coclass $r$ if $|P| = p^{c+r}$ where $c$ is the nilpotency class of $P$.
-/
@[category research open, question, AMS 20]
theorem kourovka_14_89.parts.i :
    ∀ a : ℕ, ∃ b : ℕ, ∀ (p : ℕ), p.Prime →
      ∀ (P : Type) [Group P], Finite P → IsPGroup p P → HasAbundance p P a →
        ∃ r : ℕ, r ≤ b ∧ Nat.card P = p ^ (Group.nilpotencyClass P + r) := by
  sorry

/--
(b) Let $P$ be a finite $p$-group of abundance $a$. Is there an element $s \in P$ such that
$|C_P(s)| \leqslant p^{f(a)}$ for some $f(a)$ depending only on $a$?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_89.parts.ii :
    ∀ a : ℕ, ∃ f : ℕ, ∀ (p : ℕ), p.Prime →
      ∀ (P : Type) [Group P], Finite P → IsPGroup p P → HasAbundance p P a →
        ∃ s : P, Nat.card (Subgroup.centralizer ({s} : Set P)) ≤ p ^ f := by
  sorry

/-- The trivial group has abundance $0$ for every prime $p$. -/
@[category test, AMS 20]
theorem hasAbundance_unit (p : ℕ) : HasAbundance p PUnit.{1} 0 := by
  refine ⟨0, 0, by simp, by simp, ?_⟩
  have : Unique (ConjClasses PUnit.{1}) := by
    refine ⟨⟨ConjClasses.mk 1⟩, ?_⟩
    intro c
    refine Quotient.inductionOn c ?_
    intro x
    exact congrArg ConjClasses.mk (Subsingleton.elim _ _)
  simp

end Kourovka.«14.89»
