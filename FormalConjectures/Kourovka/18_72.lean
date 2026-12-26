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
# Problem 18.72

by A. G. Myasnikov, V. A. Roman'kov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.72.
-/

@[expose] public section

namespace Kourovka.«18.72»

/--
A subgroup $H$ of $G$ is existentially closed in $G$ if every finite system of equations and
inequations with coefficients in $H$ that has a solution in $G$ also has a solution in $H$.

The $k$ unknowns are represented by the free group on $\operatorname{Fin} k$, and coefficients
from $H$ are included through the free product $H \ast F_k$.
-/
def IsExistentiallyClosed {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (k : ℕ) (E I : Finset (Monoid.Coprod H (FreeGroup (Fin k)))),
    (∃ x : Fin k → G,
      (∀ w ∈ E, Monoid.Coprod.lift H.subtype (FreeGroup.lift x) w = 1) ∧
      (∀ w ∈ I, Monoid.Coprod.lift H.subtype (FreeGroup.lift x) w ≠ 1)) →
    ∃ y : Fin k → H,
      (∀ w ∈ E, Monoid.Coprod.lift (MonoidHom.id H) (FreeGroup.lift y) w = 1) ∧
      (∀ w ∈ I, Monoid.Coprod.lift (MonoidHom.id H) (FreeGroup.lift y) w ≠ 1)

/-- A subgroup $H$ of $G$ is a free factor if $G$ is the free product of $H$ and some subgroup
$K$, via the canonical homomorphism induced by the inclusions. -/
def IsFreeFactor {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, Function.Bijective (Monoid.Coprod.lift H.subtype K.subtype)

/--
Is every existentially closed subgroup of a nonabelian free group of finite rank a nonabelian
free factor of that group?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_72 :
    ∀ (n : ℕ), 2 ≤ n → ∀ H : Subgroup (FreeGroup (Fin n)),
      IsExistentiallyClosed H → IsFreeFactor H ∧ ¬ IsMulCommutative H := by
  sorry

end Kourovka.«18.72»
