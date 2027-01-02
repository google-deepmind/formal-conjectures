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
# Problem 15.37

by F. O. Wagner

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.37.
-/

@[expose] public section

namespace Kourovka.«15.37»

/--
The iterated commutator $[x, y, \ldots, y]$ with $y$ repeated $k$ times, where
$[a, b] = a^{-1} b^{-1} a b$, as in the Notebook.
-/
def engel {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | k + 1 => (engel x y k)⁻¹ * y⁻¹ * engel x y k * y

/--
$G$ satisfies the minimum condition for centralizers: every nonempty collection of centralizers
of subsets of $G$ has a minimal element.
-/
def HasMinCentralizers (G : Type*) [Group G] : Prop :=
  ∀ C : Set (Subgroup G), C.Nonempty →
    (∀ H ∈ C, ∃ Y : Set G, H = Subgroup.centralizer Y) →
      ∃ H ∈ C, ∀ K ∈ C, K ≤ H → K = H

/--
Let $G$ be a group satisfying the minimum condition for centralizers. Suppose that $X$ is a normal
subset of $G$ such that $[x, y, \ldots, y] = 1$ for any $x, y \in X$ with $y$ repeated $f(x, y)$
times. Does $X$ generate a locally nilpotent (whence hypercentral) subgroup?

If the numbers $f(x, y)$ can be bounded, the answer is affirmative (F. O. Wagner, J. Algebra, 217,
no. 2 (1999), 448–460).

The answer is affirmative, including the unbounded case stated here. Nilradical's pinned theorem
$\texttt{K1537.notebook\_15\_37}$ proves local nilpotence (and hypercentrality) when the Engel
length may depend on each ordered pair in the normal subset. [Result and verification
record](https://nilradical.ai/results/kourovka-15-37/).
-/
@[category research solved, question, AMS 20]
theorem kourovka_15_37 :
    ∀ (G : Type) [Group G], HasMinCentralizers G →
      ∀ X : Set G, (∀ g x : G, x ∈ X → g⁻¹ * x * g ∈ X) →
        (∀ x ∈ X, ∀ y ∈ X, ∃ k : ℕ, 0 < k ∧ engel x y k = 1) →
          ∀ H : Subgroup (Subgroup.closure X), H.FG → Group.IsNilpotent H := by
  sorry

/-- If two elements commute, their first Engel commutator is trivial. -/
@[category test, AMS 20]
theorem engel_one_of_commute {G : Type*} [Group G] {x y : G} (h : Commute x y) :
    engel x y 1 = 1 := by
  simp only [engel]
  calc
    x⁻¹ * y⁻¹ * x * y = (y * x)⁻¹ * (x * y) := by group
    _ = 1 := by rw [h.eq, inv_mul_cancel]

end Kourovka.«15.37»
