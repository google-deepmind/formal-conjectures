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
# Problem 15.75(b)

by B. I. Plotkin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.75(b).
-/

@[expose] public section

namespace Kourovka.«15.75»

/--
The sequence of words $u_1 = [x, y]$ and $u_{n+1} = [[u_n, x], [u_n, y]]$, evaluated at $x$ and
$y$. Here $[a, b] = a^{-1} b^{-1} a b$, as in the Notebook. The value at index $0$ is unused and
is set to $1$.
-/
def plotkinWord {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => 1
  | 1 => x⁻¹ * y⁻¹ * x * y
  | n + 2 =>
      let u := plotkinWord x y (n + 1)
      let a := u⁻¹ * x⁻¹ * u * x
      let b := u⁻¹ * y⁻¹ * u * y
      a⁻¹ * b⁻¹ * a * b

/--
Consider the sequence $u_1 = [x, y], \ldots, u_{n+1} = [[u_n, x], [u_n, y]]$. Is it true that an
arbitrary finite group is soluble if and only if it satisfies one of these identities $u_n = 1$?

This formalizes the remaining open part (b) of Problem 15.75.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_75.parts.ii :
    ∀ (G : Type) [Group G] [Finite G],
      Group.IsSolvable G ↔ ∃ n : ℕ, 1 ≤ n ∧ ∀ x y : G, plotkinWord x y n = 1 := by
  sorry

/-- Commuting elements satisfy the first identity $u_1 = 1$. -/
@[category test, AMS 20]
theorem plotkinWord_one_of_commute {G : Type*} [Group G] {x y : G} (h : Commute x y) :
    plotkinWord x y 1 = 1 := by
  simp only [plotkinWord]
  calc
    x⁻¹ * y⁻¹ * x * y = (y * x)⁻¹ * (x * y) := by group
    _ = 1 := by rw [h.eq, inv_mul_cancel]

end Kourovka.«15.75»
