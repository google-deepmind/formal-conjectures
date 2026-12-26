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
# Problem 17.8

by A. Abdollahi

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.8.
- A. Abdollahi, *Engel elements in groups*, [arXiv:1002.0309](https://arxiv.org/abs/1002.0309).
-/

@[expose] public section

namespace Kourovka.«17.8»

/--
The left-normed commutator $[x, {}_n y] = [x, y, \ldots, y]$ with $n$ copies of $y$, where
$[x, {}_0 y] = x$ and $[x, y] = x^{-1} y^{-1} x y$, as in the Notebook.
-/
def engelCommutator {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => (engelCommutator x y n)⁻¹ * y⁻¹ * engelCommutator x y n * y

/--
An element $y$ is a left Engel element if for every $x \in G$ there is some $n$, possibly
depending on $x$, such that $[x, {}_n y] = 1$.
-/
def IsLeftEngel {G : Type*} [Group G] (y : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, engelCommutator x y n = 1

/--
An element $x$ is a right Engel element if for every $y \in G$ there is some $n$, possibly
depending on $y$, such that $[x, {}_n y] = 1$.
-/
def IsRightEngel {G : Type*} [Group G] (x : G) : Prop :=
  ∀ y : G, ∃ n : ℕ, engelCommutator x y n = 1

/--
An element $x$ is a bounded right Engel element if there is some $n$ such that
$[x, {}_n y] = 1$ for every $y \in G$.
-/
def IsBoundedRightEngel {G : Type*} [Group G] (x : G) : Prop :=
  ∃ n : ℕ, ∀ y : G, engelCommutator x y n = 1

/--
(a) Is there a group containing a right Engel element which is not a left Engel element?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_8.parts.i :
    ∃ (G : Type) (_ : Group G) (x : G), IsRightEngel x ∧ ¬ IsLeftEngel x := by
  sorry

/--
(b) Is there a group containing a bounded right Engel element which is not a left Engel
element?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_8.parts.ii :
    ∃ (G : Type) (_ : Group G) (x : G), IsBoundedRightEngel x ∧ ¬ IsLeftEngel x := by
  sorry

/-- Iterated commutators starting with the identity element are trivial. -/
@[category test, AMS 20]
theorem engelCommutator_one {G : Type*} [Group G] (y : G) (n : ℕ) :
    engelCommutator (1 : G) y n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [engelCommutator, ih]

end Kourovka.«17.8»
