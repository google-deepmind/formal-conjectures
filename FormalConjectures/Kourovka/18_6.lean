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
# Problem 18.6

by G. N. Arzhantseva

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.6.
-/

@[expose] public section

namespace Kourovka.«18.6»

open scoped Pointwise

/-- A mean on `X` is a finitely additive probability set function defined on every subset. -/
def IsMean {X : Type*} (μ : Set X → ℝ) : Prop :=
  μ Set.univ = 1 ∧ (∀ A, 0 ≤ μ A) ∧
    ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B

/--
A (discrete) group $G$ is amenable if it admits a left-invariant mean: a finitely additive
probability set function $\mu$ on all subsets of $G$ with $\mu(gA) = \mu(A)$ for all $g$ and $A$.
-/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ μ : Set G → ℝ, IsMean μ ∧ ∀ (g : G) (A : Set G), μ ((g • ·) '' A) = μ A

/--
A group $G$ is residually amenable if for every $g \ne 1$ there is a homomorphism from $G$ to an
amenable group $A$ that does not send $g$ to $1$.
-/
def IsResiduallyAmenable (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (A : Type) (_ : Group A), IsAmenable A ∧ ∃ φ : G →* A, φ g ≠ 1

/--
A group is a finitely generated one-relator group if it is isomorphic to
$\langle x_1, \ldots, x_n \mid r \rangle$ for some $n$ and a single relator $r$.
-/
def IsFinitelyGeneratedOneRelator (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (r : FreeGroup (Fin n)), Nonempty (G ≃* PresentedGroup ({r} : Set (FreeGroup (Fin n))))

/--
Is every finitely generated one-relator group residually amenable?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_6 :
    ∀ (G : Type) (_ : Group G), IsFinitelyGeneratedOneRelator G → IsResiduallyAmenable G := by
  sorry

end Kourovka.«18.6»
