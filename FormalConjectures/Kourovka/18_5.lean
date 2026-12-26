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
# Problem 18.5

by B. Amberg

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.5.
-/

@[expose] public section

namespace Kourovka.«18.5»

open scoped TensorProduct

/--
The torsion-free rank of a solvable group: the sum of the dimensions over $\mathbb{Q}$ of the
rationalizations of the abelian factors of its derived series.
-/
noncomputable def torsionFreeRank (G : Type*) [Group G] : Cardinal :=
  Cardinal.sum fun i : ℕ =>
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (Subgroup.derivedSeries G i)))

/--
Let $G = AB$ be a solvable group of finite torsion-free rank that is the product of two subgroups
$A$ and $B$. Is $r_0(G) = r_0(A) + r_0(B) - r_0(A \cap B)$?

The equality is written without subtraction. It is known that
$r_0(G) \leqslant r_0(A) + r_0(B) - r_0(A \cap B)$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_5 :
    ∀ (G : Type) (_ : Group G), Group.IsSolvable G →
      torsionFreeRank G < Cardinal.aleph0 →
      ∀ A B : Subgroup G, (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
        torsionFreeRank G + torsionFreeRank (A ⊓ B : Subgroup G) =
          torsionFreeRank A + torsionFreeRank B := by
  sorry

end Kourovka.«18.5»
