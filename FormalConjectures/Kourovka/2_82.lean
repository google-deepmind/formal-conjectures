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
# Problem 2.82

by A. I. Shirshov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 2.82.
-/

@[expose] public section

namespace Kourovka.«2.82»

/-- The left-normed commutator $[x, y, \ldots, y]$ with $n$ copies of $y$, where
$[x, y] = x^{-1} y^{-1} x y$. -/
def engelCommutator {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => (engelCommutator x y n)⁻¹ * y⁻¹ * engelCommutator x y n * y

/-- A group satisfies the $n$th Engel condition if $[x, y, \ldots, y] = 1$ with $n$ copies of
$y$, for all $x, y$. -/
def IsNEngel (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ x y : G, engelCommutator x y n = 1

/--
Can the class of groups satisfying the $n$th Engel condition be defined by identities $u = v$,
where $u$ and $v$ are words without negative powers of variables?

Positive words are elements of the free monoid `FreeMonoid ℕ`. The answer is known to be
affirmative for $n = 1, 2, 3$ (A. I. Shirshov, 1963) and for $n = 4$ (G. Traustason, 1999).
-/
@[category research open, question, AMS 20]
theorem kourovka_2_82 :
    ∀ n : ℕ, 5 ≤ n →
      ∃ W : Set (FreeMonoid ℕ × FreeMonoid ℕ), ∀ (G : Type) [Group G],
        IsNEngel G n ↔
          ∀ p ∈ W, ∀ f : FreeMonoid ℕ →* G, f p.1 = f p.2 := by
  sorry

/-- Every commutative group satisfies the first Engel condition. -/
@[category test, AMS 20]
theorem isNEngel_one_of_commGroup (G : Type*) [CommGroup G] : IsNEngel G 1 := by
  intro x y
  simp [engelCommutator, mul_comm]

end Kourovka.«2.82»
