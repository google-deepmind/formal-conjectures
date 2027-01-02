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
# Kourovka Notebook Problem 21.112(b)

by D. O. Revin and N. Y. Yang

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.112(b).

- [Re25] D. O. Revin, *The Baer–Suzuki width of a complete class of finite groups*,
  Algebra i Analiz 37, no. 1 (2025), 141–176.
-/

@[expose] public section

namespace Kourovka.«21.112b»

/-- A class of finite groups, modeled as a predicate on finite groups in `Type`. -/
abbrev FiniteGroupClass := ∀ (G : Type) [Group G] [Finite G], Prop

/-- A nonempty class $\mathcal{X}$ of finite groups is *complete* if it is closed under
isomorphisms, subgroups, homomorphic images, and extensions. -/
def IsComplete (X : FiniteGroupClass) : Prop :=
  (∃ (G : Type) (_ : Group G) (_ : Finite G), X G) ∧
  (∀ (G H : Type) [Group G] [Finite G] [Group H] [Finite H], (G ≃* H) → X G → X H) ∧
  (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), X G → X H) ∧
  (∀ (G H : Type) [Group G] [Finite G] [Group H] [Finite H] (f : G →* H),
    Function.Surjective f → X G → X H) ∧
  (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    X N → X (G ⧸ N) → X G)

/-- A complete class $\mathcal{X}$ (other than the class of all finite groups) has
*symmetric boundary* $n$ if $n$ is the largest integer such that $S_n \in \mathcal{X}$. -/
def HasSymmetricBoundary (X : FiniteGroupClass) (n : ℕ) : Prop :=
  (¬ ∀ (G : Type) [Group G] [Finite G], X G) ∧
  X (Equiv.Perm (Fin n)) ∧
  ∀ k : ℕ, n < k → ¬ X (Equiv.Perm (Fin k))

/-- A class $\mathcal{X}$ satisfies the *$m$-element Baer–Suzuki property* if for every finite
group $G$ and every conjugacy class $D$ of $G$, whenever every $m$ elements of $D$ generate
a subgroup in $\mathcal{X}$, the subgroup $\langle D \rangle$ belongs to $\mathcal{X}$. -/
def HasBaerSuzukiProperty (X : FiniteGroupClass) (m : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (x : G),
    let D : Set G := {y | ∃ g : G, g * x * g⁻¹ = y}
    (∀ f : Fin m → G, (∀ i, f i ∈ D) → X (Subgroup.closure (Set.range f))) →
    X (Subgroup.closure D)

/-- The *Baer–Suzuki width* $\mathrm{BS}(\mathcal{X})$ is the smallest nonnegative integer $m$
for which $\mathcal{X}$ satisfies the $m$-element Baer–Suzuki property. -/
def HasBaerSuzukiWidth (X : FiniteGroupClass) (m : ℕ) : Prop :=
  HasBaerSuzukiProperty X m ∧ ∀ k < m, ¬ HasBaerSuzukiProperty X k

/-- For $n \ge 1$, $f_-(n)$ is the minimum of $\mathrm{BS}(\mathcal{X})$ over all complete
classes $\mathcal{X}$ of finite groups with symmetric boundary $n$. -/
noncomputable def fMinus (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ X : FiniteGroupClass,
    IsComplete X ∧ HasSymmetricBoundary X n ∧ HasBaerSuzukiWidth X m}

/--
For every positive integer $n \neq 3$, let $f_-(n)$ be the minimum of the Baer–Suzuki width
$\mathrm{BS}(\mathcal{X})$ where $\mathcal{X}$ runs over all complete classes of finite groups
of symmetric boundary $n$. Is it true that $f_-(n) = n$ for all positive integers $n \neq 3$?

This is known to hold for $n = 1, 2, 4$ [Re25].
-/
@[category research open, question, AMS 20]
theorem kourovka_21_112b :
    ∀ n : ℕ, 1 ≤ n → n ≠ 3 → fMinus n = n := by
  sorry

end Kourovka.«21.112b»
