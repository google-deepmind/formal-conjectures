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
# Problem 16.16

by V. V. Bludov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.16.
-/

@[expose] public section

namespace Kourovka.«16.16»

/--
The left-normed commutator $[h, g, \ldots, g]$ with $k$ copies of $g$, where
$[x, y] = x^{-1} y^{-1} x y$, as in the Notebook.
-/
def engelCommutator {G : Type*} [Group G] (h g : G) : ℕ → G
  | 0 => h
  | k + 1 => (engelCommutator h g k)⁻¹ * g⁻¹ * engelCommutator h g k * g

/-- An element $g$ is an *Engel element* if for every $h$ there is some $k$, possibly depending
on $h$, such that $[h, g, \ldots, g] = 1$ with $k$ copies of $g$. -/
def IsEngelElement {G : Type*} [Group G] (g : G) : Prop :=
  ∀ h : G, ∃ k : ℕ, engelCommutator h g k = 1

/-- The relation $\le$ is a linear order on $G$. -/
def IsLinearOrderRelation {G : Type*} (le : G → G → Prop) : Prop :=
  (∀ a, le a a) ∧ (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧ (∀ a b, le a b ∨ le b a)

/-- A group is *right-orderable* if it admits a linear order invariant under right
multiplication. -/
def IsRightOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop, IsLinearOrderRelation le ∧
    ∀ a b c : G, le a b → le (a * c) (b * c)

/-- A group is *linearly orderable* if it admits a linear order invariant under both left and
right multiplication. -/
def IsLinearlyOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop, IsLinearOrderRelation le ∧
    (∀ a b c : G, le a b → le (a * c) (b * c)) ∧
    (∀ a b c : G, le a b → le (c * a) (c * b))

/--
(a) Does the set of Engel elements form a subgroup in every group without elements of order $2$?

The answer is negative. Nilradical's [counterexample and recorded
verification](https://nilradical.ai/results/kourovka-16-16/) gives two left Engel elements in a
bi-ordered group whose product is not left Engel. That group is torsion-free, since right
multiplication makes the powers of each nonidentity element strictly monotone, so the same example
refutes all four parts. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_16_16.parts.i :
    ¬ (∀ (G : Type) [Group G], (∀ x : G, orderOf x ≠ 2) →
        ∃ S : Subgroup G, (S : Set G) = {g | IsEngelElement g} ) := by
  sorry

/--
(b) Does the set of Engel elements form a subgroup in every torsion-free group?

The answer is negative. Nilradical's [counterexample and recorded
verification](https://nilradical.ai/results/kourovka-16-16/) gives two left Engel elements in a
bi-ordered group whose product is not left Engel. That group is torsion-free, since right
multiplication makes the powers of each nonidentity element strictly monotone, so the same example
refutes all four parts. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_16_16.parts.ii :
    ¬ (∀ (G : Type) [Group G], IsMulTorsionFree G →
        ∃ S : Subgroup G, (S : Set G) = {g | IsEngelElement g} ) := by
  sorry

/--
(c) Does the set of Engel elements form a subgroup in every right-ordered group?

The answer is negative. Nilradical's [counterexample and recorded
verification](https://nilradical.ai/results/kourovka-16-16/) gives two left Engel elements in a
bi-ordered group whose product is not left Engel. That group is torsion-free, since right
multiplication makes the powers of each nonidentity element strictly monotone, so the same example
refutes all four parts. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 6 20]
theorem kourovka_16_16.parts.iii :
    ¬ (∀ (G : Type) [Group G], IsRightOrderable G →
        ∃ S : Subgroup G, (S : Set G) = {g | IsEngelElement g} ) := by
  sorry

/--
(d) Does the set of Engel elements form a subgroup in every linearly ordered group?

The answer is negative. Nilradical's [counterexample and recorded
verification](https://nilradical.ai/results/kourovka-16-16/) gives two left Engel elements in a
bi-ordered group whose product is not left Engel. That group is torsion-free, since right
multiplication makes the powers of each nonidentity element strictly monotone, so the same example
refutes all four parts. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 6 20]
theorem kourovka_16_16.parts.iv :
    ¬ (∀ (G : Type) [Group G], IsLinearlyOrderable G →
        ∃ S : Subgroup G, (S : Set G) = {g | IsEngelElement g} ) := by
  sorry

/-- Every central element is an Engel element. -/
@[category test, AMS 20]
theorem isEngelElement_of_mem_center {G : Type*} [Group G] {g : G}
    (hg : g ∈ Subgroup.center G) : IsEngelElement g := by
  intro h
  refine ⟨1, ?_⟩
  have hc : g * h = h * g := (Subgroup.mem_center_iff.mp hg h).symm
  simp only [engelCommutator]
  calc
    h⁻¹ * g⁻¹ * h * g = h⁻¹ * g⁻¹ * (g * h) := by rw [hc]; group
    _ = 1 := by group

end Kourovka.«16.16»
