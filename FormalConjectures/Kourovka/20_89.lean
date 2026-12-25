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
# Problem 20.89

by P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.89.
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«20.89»

/-- The left-normed commutator $[\dots[[x, g], g], \dots, g]$ with $g$ repeated $n$ times. -/
def engelCommutator {G : Type*} [Group G] (x g : G) : ℕ → G
  | 0 => x
  | n + 1 => ⁅engelCommutator x g n, g⁆

/--
An element $g$ of a group $G$ is *almost Engel* if there is a finite subset $E(g) \subseteq G$
such that for every $x \in G$ all sufficiently long left-normed commutators
$[\dots[[x, g], g], \dots, g]$ belong to $E(g)$.
-/
def IsAlmostEngel {G : Type*} [Group G] (g : G) : Prop :=
  ∃ E : Set G, E.Finite ∧ ∀ x : G, ∃ N : ℕ, ∀ n ≥ N, engelCommutator x g n ∈ E

/-- An element $g$ of a group $G$ is *Engel* if for every $x \in G$ some left-normed commutator
$[\dots[[x, g], g], \dots, g]$ is trivial. -/
def IsEngel {G : Type*} [Group G] (g : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, engelCommutator x g n = 1

/--
A group is *linear* if it is isomorphic to a subgroup of $\mathrm{GL}_n(K)$ for some $n$ and some
field $K$.
-/
def IsLinearGroup (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (n : ℕ) (H : Subgroup (GL (Fin n) K)), Nonempty (G ≃* H)

/--
Is the set of almost Engel elements of a linear group a subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_89 :
    ∀ (G : Type) [Group G], IsLinearGroup G →
      ∃ S : Subgroup G, (S : Set G) = {g : G | IsAlmostEngel g} := by
  sorry

/-- Every Engel element is almost Engel (take $E(g) = \{1\}$). -/
@[category test, AMS 20]
theorem IsEngel.isAlmostEngel {G : Type*} [Group G] {g : G} (hg : IsEngel g) :
    IsAlmostEngel g := by
  refine ⟨{1}, Set.finite_singleton 1, fun x => ?_⟩
  obtain ⟨n, hn⟩ := hg x
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [← Nat.add_assoc, engelCommutator, ih]
    simp

/-- The identity is an almost Engel element. -/
@[category test, AMS 20]
theorem isAlmostEngel_one {G : Type*} [Group G] : IsAlmostEngel (1 : G) := by
  refine IsEngel.isAlmostEngel fun x => ⟨1, ?_⟩
  simp [engelCommutator]

end Kourovka.«20.89»
