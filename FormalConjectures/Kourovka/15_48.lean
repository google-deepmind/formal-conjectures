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
# Problem 15.48

by C. R. Leedham-Green

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.48.
-/

@[expose] public section

namespace Kourovka.«15.48»

/--
`MultiplicationChain X n S` means that the set $S$ of available elements is obtained from $X$
after $n$ multiplications. Each multiplication multiplies two previously available elements and
adds the product to the available elements.
-/
inductive MultiplicationChain {G : Type*} [Mul G] (X : Set G) : ℕ → Set G → Prop
  | zero : MultiplicationChain X 0 X
  | mul {n : ℕ} {S : Set G} (h : MultiplicationChain X n S) {a b : G}
      (ha : a ∈ S) (hb : b ∈ S) : MultiplicationChain X (n + 1) (insert (a * b) S)

/--
Let $G$ be any non-trivial finite group, and let $X$ be any generating set for $G$. Is it true
that every element of $G$ can be obtained from $X$ using fewer than $2 \log_2 |G|$
multiplications?

When counting the number of multiplications on a path from the generators to a given element, at
each step one can use the elements obtained at previous steps. Only multiplications are allowed;
inversions are not separate operations.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_48 :
    ∀ (G : Type) [Group G] [Finite G], Nontrivial G →
      ∀ X : Set G, Subgroup.closure X = ⊤ →
        ∀ g : G, ∃ (n : ℕ) (S : Set G),
          MultiplicationChain X n S ∧ g ∈ S ∧
            (n : ℝ) < 2 * Real.logb 2 (Nat.card G) := by
  sorry

/-- The product of two generators is obtained with one multiplication. -/
@[category test, AMS 20]
theorem mul_mem_multiplicationChain {G : Type*} [Mul G] {X : Set G} {a b : G}
    (ha : a ∈ X) (hb : b ∈ X) :
    MultiplicationChain X 1 (insert (a * b) X) :=
  MultiplicationChain.mul MultiplicationChain.zero ha hb

end Kourovka.«15.48»
