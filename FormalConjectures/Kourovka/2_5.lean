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
# Conjecture 2.5

by V. G. Vilyatser

According to Plotkin, a group is called an $NR$-group if the set of its nil-elements coincides
with the locally nilpotent radical, or, which is equivalent, if every inner automorphism of it is
locally stable. Can an $NR$-group have a nil-automorphism that is not locally stable?

We use the following standard meanings of the terms.

* A nil-element (Engel element) of $G$ is an element $g$ such that for every $x \in G$ there is
  $n$ with $[x, {}_n g] = 1$.
* The locally nilpotent radical (Hirsch–Plotkin radical) of $G$ is the largest normal locally
  nilpotent subgroup. Its elements are the elements lying in some normal locally nilpotent
  subgroup.
* An automorphism $\varphi$ is a nil-automorphism if for every $a \in G$ there is $n$ with
  $[a, {}_n \varphi] = 1$, where $[a, \varphi] = a^{-1} \varphi(a)$.
* An automorphism $\varphi$ is stable on a $\varphi$-invariant subgroup $H$ if $H$ has a finite
  series $H = H_0 \ge H_1 \ge \dots \ge H_n = 1$ of $\varphi$-invariant subgroups, normal in $H$,
  such that $\varphi$ acts trivially on every factor $H_i / H_{i+1}$.
* An automorphism $\varphi$ is locally stable if it is stable on every finitely generated
  $\varphi$-invariant subgroup.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 2.5.
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«2.5»

variable {G : Type*} [Group G]

/-- The iterated commutator $[x, {}_n y]$, defined by $[x, {}_0 y] = x$ and
$[x, {}_{n+1} y] = [[x, {}_n y], y]$. -/
def engelCommutator (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => ⁅engelCommutator x y n, y⁆

/-- A nil-element (Engel element) of a group: an element $g$ such that for every $x$ there is $n$
with $[x, {}_n g] = 1$. -/
def IsNilElement (g : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, engelCommutator x g n = 1

/-- A subgroup is locally nilpotent if each of its finitely generated subgroups is nilpotent. -/
def IsLocallyNilpotent (N : Subgroup G) : Prop :=
  ∀ K : Subgroup G, K ≤ N → K.FG → Group.IsNilpotent K

/-- The locally nilpotent radical (Hirsch–Plotkin radical) of a group, as a set: the union of all
normal locally nilpotent subgroups. By the theorem of Hirsch and Plotkin this is the largest
normal locally nilpotent subgroup. -/
def locallyNilpotentRadical (G : Type*) [Group G] : Set G :=
  {g | ∃ N : Subgroup G, N.Normal ∧ IsLocallyNilpotent N ∧ g ∈ N}

/-- An $NR$-group (in the sense of Plotkin) is a group whose set of nil-elements coincides with the
locally nilpotent radical. -/
def IsNRGroup (G : Type*) [Group G] : Prop :=
  {g : G | IsNilElement g} = locallyNilpotentRadical G

/-- The iterated commutator $[a, {}_n \varphi]$ of an element with an automorphism, defined by
$[a, {}_0 \varphi] = a$ and
$[a, {}_{n+1} \varphi] = [a, {}_n \varphi]^{-1} \varphi([a, {}_n \varphi])$. -/
def autCommutator (φ : G ≃* G) (a : G) : ℕ → G
  | 0 => a
  | n + 1 => (autCommutator φ a n)⁻¹ * φ (autCommutator φ a n)

/-- A nil-automorphism: for every $a$ there is $n$ with $[a, {}_n \varphi] = 1$. -/
def IsNilAutomorphism (φ : G ≃* G) : Prop :=
  ∀ a : G, ∃ n : ℕ, autCommutator φ a n = 1

/-- The automorphism $\varphi$ is stable on the subgroup $H$: $H$ and all members of a finite
descending series $H = S_0 \ge S_1 \ge \dots \ge S_n = 1$ are $\varphi$-invariant, each $S_i$ is
normal in $H$, and $\varphi$ acts trivially on each factor $S_i / S_{i+1}$. -/
def IsStableOn (φ : G ≃* G) (H : Subgroup G) : Prop :=
  ∃ (n : ℕ) (S : ℕ → Subgroup G), S 0 = H ∧ S n = ⊥ ∧ Antitone S ∧
    ∀ i, (∀ h ∈ H, ∀ x ∈ S i, h * x * h⁻¹ ∈ S i) ∧ (∀ x ∈ S i, φ x ∈ S i) ∧
      ∀ x ∈ S i, x⁻¹ * φ x ∈ S (i + 1)

/-- The automorphism $\varphi$ is locally stable if it is stable on every finitely generated
$\varphi$-invariant subgroup. -/
def IsLocallyStable (φ : G ≃* G) : Prop :=
  ∀ H : Subgroup G, H.FG → (∀ h ∈ H, φ h ∈ H) → IsStableOn φ H

/--
Can an $NR$-group have a nil-automorphism that is not locally stable?
-/
@[category research open, question, AMS 20]
theorem kourovka_2_5 :
    ∃ (G : Type) (_ : Group G), IsNRGroup G ∧
      ∃ φ : G ≃* G, IsNilAutomorphism φ ∧ ¬ IsLocallyStable φ := by
  sorry

/-- In an abelian group every element is a nil-element. -/
@[category test, AMS 20]
theorem isNilElement_of_commGroup {A : Type*} [CommGroup A] (a : A) : IsNilElement a := by
  intro x
  refine ⟨1, ?_⟩
  simp [engelCommutator, commutatorElement_def]

/-- Abelian groups are locally nilpotent. -/
@[category test, AMS 20]
theorem isLocallyNilpotent_top_of_commGroup {A : Type*} [CommGroup A] :
    IsLocallyNilpotent (⊤ : Subgroup A) := by
  intro K _ _
  infer_instance

/-- Abelian groups are $NR$-groups. -/
@[category test, AMS 20]
theorem isNRGroup_of_commGroup (A : Type*) [CommGroup A] : IsNRGroup A := by
  ext g
  exact ⟨fun _ => ⟨⊤, inferInstance, isLocallyNilpotent_top_of_commGroup, trivial⟩,
    fun _ => isNilElement_of_commGroup g⟩

/-- The identity automorphism is a nil-automorphism. -/
@[category test, AMS 20]
theorem isNilAutomorphism_refl : IsNilAutomorphism (MulEquiv.refl G) := by
  intro a
  exact ⟨1, by simp [autCommutator]⟩

/-- The identity automorphism is locally stable. -/
@[category test, AMS 20]
theorem isLocallyStable_refl : IsLocallyStable (MulEquiv.refl G) := by
  intro H _ _
  refine ⟨1, fun i => if i = 0 then H else ⊥, rfl, rfl, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j = 0
    · simp [hj, show i = 0 by omega]
    · simp [hj]
  · intro i
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, Nat.zero_add, one_ne_zero, MulEquiv.refl_apply, inv_mul_cancel]
      exact ⟨fun h hh x hx => H.mul_mem (H.mul_mem hh hx) (H.inv_mem hh), fun x hx => hx,
        fun _ _ => Subgroup.one_mem _⟩
    · simp only [hi, ↓reduceIte, add_eq_zero, one_ne_zero, and_false, Subgroup.mem_bot,
        MulEquiv.refl_apply]
      refine ⟨fun h _ x hx => ?_, fun x hx => hx, fun x hx => ?_⟩
      · simp [hx]
      · simp [hx]

end Kourovka.«2.5»
