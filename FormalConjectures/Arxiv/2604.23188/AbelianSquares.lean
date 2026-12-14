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
# Abelian squares in binary words

An abelian square is a word $xy$ where $y$ is a permutation of $x$. Fici and Saarela conjectured
that every binary word of length $n$ contains at least $\lfloor n / 4\rfloor$ distinct abelian
squares as factors.

*Reference:* [arxiv/2604.23188](https://arxiv.org/abs/2604.23188)
**Binary words containing few abelian squares**
by *Szilárd Zsolt Fazekas, Adam Mammoliti, Robert Mercaş, Jamie Simpson*
-/

@[expose] public section

namespace Arxiv.«2604.23188»

/-- A word is an abelian square if it is a nonempty word followed by a permutation of it. -/
def IsAbelianSquare (u : List Bool) : Prop :=
  ∃ x y : List Bool, x ≠ [] ∧ x.Perm y ∧ u = x ++ y

/-- The set of distinct abelian squares occurring as factors of `w`. -/
def abelianSquareFactors (w : List Bool) : Set (List Bool) :=
  {u | IsAbelianSquare u ∧ u <:+: w}

/-- **Fici–Saarela conjecture**: a binary word of length $n$ contains at least
$\lfloor n / 4\rfloor$ distinct abelian squares. -/
@[category research open, AMS 5 68]
theorem fici_saarela_abelian_squares (w : List Bool) :
    ((w.length / 4 : ℕ) : ℕ∞) ≤ (abelianSquareFactors w).encard := by
  sorry

end Arxiv.«2604.23188»
