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

/-- An element $g$ is an *Engel element* if for every $h$ there is some $k$, possibly depending
on $h$, such that $[h, g, \ldots, g] = 1$ with $k$ copies of $g$. -/
def IsEngelElement {G : Type*} [Group G] (g : G) : Prop :=
  ∀ h : G, ∃ k : ℕ, engelCommutator h g k = 1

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
