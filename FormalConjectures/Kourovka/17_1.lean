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
# Problem 17.1

by I. M. Isaacs (posed by A. Abdollahi)

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.1.

A partition of a group is a representation of it as a union of some of its proper subgroups
(the components) that intersect pairwise trivially (see Problem 15.26 of the notebook).
-/

@[expose] public section

namespace Kourovka.«17.1»

/--
An indexed family of subgroups $P$ of a group $G$ is a partition of $G$ if its members are proper subgroups of $G$ (the components)
such that every element of $G$ lies in some component and any two distinct components intersect
only in the identity.
-/
structure IsPartition {ι : Type} (G : Type) [Group G] (P : ι → Subgroup G) : Prop where
  /-- Every component is a proper subgroup. -/
  proper : ∀ i, P i ≠ ⊤
  /-- Every element lies in some component. -/
  covers : ∀ g : G, ∃ i, g ∈ P i
  /-- Distinct components intersect trivially. -/
  pairwise : ∀ i j, i ≠ j → ∀ g : G, g ∈ P i → g ∈ P j → g = 1

/-- The three subgroups of order $2$ of the Klein four-group $C_2 \times C_2$, indexed by
$0, 1, 2$: $\langle (1,0) \rangle$, $\langle (0,1) \rangle$ and $\langle (1,1) \rangle$. -/
def kleinComponent : Fin 3 → Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
  ![Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)),
    Subgroup.zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)),
    Subgroup.zpowers (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))]

@[category API, AMS 20]
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

@[category API, AMS 20]
lemma mem_zpowers_klein_iff (a x : Klein) : x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  have h2 : ∀ m : ℤ, a ^ m = 1 ∨ a ^ m = a := fun m => by
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
    · left; simp [zpow_mul, show a ^ 2 = 1 by revert a; decide]
    · right; simp [zpow_add, zpow_mul, show a ^ 2 = 1 by revert a; decide]
  rw [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ h2 k, by rintro (rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, by simp⟩]⟩

@[category API, AMS 20]
lemma mem_kleinComponent_iff (i : Fin 3) (x : Klein) :
    x ∈ kleinComponent i ↔ x = 1 ∨ x = ![Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2),
      Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1)] i := by
  fin_cases i <;> exact mem_zpowers_klein_iff _ _

@[category test, AMS 20]
theorem isPartition_kleinComponent : IsPartition _ kleinComponent := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_kleinComponent_iff, ne_eq, Subgroup.eq_top_iff']; decide
  · simp only [mem_kleinComponent_iff]; decide
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [mem_kleinComponent_iff] <;> decide

/--
(I. M. Isaacs). Does there exist a finite group partitioned by subgroups of equal order not all
of which are abelian?

It is known that such a group must be of prime exponent (I. M. Isaacs, Pacific J. Math., 49
(1973), 109–116).

An unrefereed preprint by Ali Uyar (December 15, 2026,
[doi:10.5281/zenodo.25251120](https://doi.org/10.5281/zenodo.25251120)) claims an affirmative
solution, with an end-to-end Lean 4 formalization: a group of order $3^9 = 19{,}683$ partitioned
into $757$ subgroups of order $27$, exactly one of which is nonabelian. The claim has not yet
been independently verified, so the problem is kept as research open.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_1 :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (ι : Type) (_ : Finite ι) (P : ι → Subgroup G),
      IsPartition G P ∧ (∀ i j, Nat.card (P i) = Nat.card (P j)) ∧
        ∃ i, ¬ ∀ a b : P i, a * b = b * a := by
  sorry

end Kourovka.«17.1»
