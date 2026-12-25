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
# Problem 17.9

by A. Abdollahi

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.9.
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«17.9»

/--
The left-normed commutator $[x, {}_n y] = [\ldots[[x, y], y], \ldots, y]$ with $n$ copies of $y$,
where $[x, {}_0 y] = x$ and $[x, y] = x^{-1} y^{-1} x y$.
-/
def engelCommutator {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => ⁅engelCommutator x y n, y⁆

/--
An element $y$ of a group $G$ is a left Engel element if for every $x \in G$ there is some $n$
with $[x, {}_n y] = 1$.
-/
def IsLeftEngel {G : Type*} [Group G] (y : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, engelCommutator x y n = 1

/--
Is there a group containing a left Engel element whose inverse is not a left Engel element?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_9 :
    ∃ (G : Type) (_ : Group G) (y : G), IsLeftEngel y ∧ ¬ IsLeftEngel y⁻¹ := by
  sorry

end Kourovka.«17.9»
