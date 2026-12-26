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
# Problem 17.4

by A. Abdollahi

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.4.
- A. Abdollahi, *Engel elements in groups*, [arXiv:1002.0309](https://arxiv.org/abs/1002.0309).
-/

@[expose] public section

namespace Kourovka.«17.4»

/--
The left-normed commutator $[x, {}_n y] = [x, y, \ldots, y]$ with $n$ copies of $y$, where
$[x, {}_0 y] = x$ and $[x, y] = x^{-1} y^{-1} x y$, as in the Notebook.
-/
def engelCommutator {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => (engelCommutator x y n)⁻¹ * y⁻¹ * engelCommutator x y n * y

/-- An element $x$ is a right $n$-Engel element if $[x, {}_n y] = 1$ for every $y \in G$. -/
def IsRightNEngel {G : Type*} [Group G] (n : ℕ) (x : G) : Prop :=
  ∀ y : G, engelCommutator x y n = 1

/-- A group is locally nilpotent if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/-- The assertion of part (a): in every locally nilpotent group, the normal closure of every
right $4$-Engel element is nilpotent. -/
def RightFourEngelNormalClosuresNilpotent : Prop :=
  ∀ (G : Type) [Group G], IsLocallyNilpotent G →
    ∀ x : G, IsRightNEngel 4 x → Group.IsNilpotent (Subgroup.normalClosure ({x} : Set G))

/--
(a) Let $x$ be a right $4$-Engel element of a group $G$. Is the normal closure
$\langle x \rangle^G$ of $x$ in $G$ nilpotent if $G$ is locally nilpotent?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_4.parts.i :
    ∀ (G : Type) [Group G], IsLocallyNilpotent G →
      ∀ x : G, IsRightNEngel 4 x →
        Group.IsNilpotent (Subgroup.normalClosure ({x} : Set G)) := by
  sorry

/--
(b) If the answer to (a) is affirmative, is there a uniform bound on the nilpotency class of
$\langle x \rangle^G$, independent of the locally nilpotent group $G$ and the right $4$-Engel
element $x$?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_4.parts.ii :
    RightFourEngelNormalClosuresNilpotent →
      ∃ c : ℕ, ∀ (G : Type) [Group G], IsLocallyNilpotent G →
        ∀ x : G, IsRightNEngel 4 x →
          Group.nilpotencyClass (Subgroup.normalClosure ({x} : Set G)) ≤ c := by
  sorry

/--
(c) Let $x$ be a right $4$-Engel element of an arbitrary group $G$. Is the normal closure
$\langle x \rangle^G$ always nilpotent?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_4.parts.iii :
    ∀ (G : Type) [Group G] (x : G), IsRightNEngel 4 x →
      Group.IsNilpotent (Subgroup.normalClosure ({x} : Set G)) := by
  sorry

/-- Iterated commutators starting with the identity element are trivial. -/
@[category test, AMS 20]
theorem engelCommutator_one {G : Type*} [Group G] (y : G) (n : ℕ) :
    engelCommutator (1 : G) y n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [engelCommutator, ih]

end Kourovka.«17.4»
