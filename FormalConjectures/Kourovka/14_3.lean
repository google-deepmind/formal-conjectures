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
# Problem 14.3

by R. Zh. Aleev

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.3.
-/

@[expose] public section

namespace Kourovka.«14.3»

/-- An element of the integral group ring $\mathbb{Z}[G]$ is *symmetric* if it is fixed by the
canonical anti-involution, which sends $\sum_g a_g g$ to $\sum_g a_g g^{-1}$. -/
def IsSymmetric {G : Type*} [Group G] (x : MonoidAlgebra ℤ G) : Prop :=
  MonoidAlgebra.mapDomain (fun g : G => g⁻¹) x = x

/--
Is it true that every central unit of the integral group ring of a finite group is a product of
a central element of the group and a symmetric central unit? (A unit is symmetric if it is fixed
by the canonical antiinvolution that transposes the coefficients at the mutually inverse
elements.)
-/
@[category research open, question, AMS 16 20]
theorem kourovka_14_3 :
    ∀ (G : Type) [Group G] [Finite G] (u : (MonoidAlgebra ℤ G)ˣ),
      (u : MonoidAlgebra ℤ G) ∈ Subring.center (MonoidAlgebra ℤ G) →
      ∃ (z : G) (v : (MonoidAlgebra ℤ G)ˣ),
        z ∈ Subgroup.center G ∧
        (v : MonoidAlgebra ℤ G) ∈ Subring.center (MonoidAlgebra ℤ G) ∧
        IsSymmetric (v : MonoidAlgebra ℤ G) ∧
        (u : MonoidAlgebra ℤ G) = MonoidAlgebra.of ℤ G z * (v : MonoidAlgebra ℤ G) := by
  sorry

/-- The identity element of an integral group ring is symmetric. -/
@[category test, AMS 16 20]
theorem isSymmetric_one (G : Type*) [Group G] :
    IsSymmetric (1 : MonoidAlgebra ℤ G) := by
  unfold IsSymmetric
  change MonoidAlgebra.mapDomain (fun g : G => g⁻¹) (MonoidAlgebra.single 1 1) =
    MonoidAlgebra.single 1 1
  rw [MonoidAlgebra.mapDomain_single, inv_one]

end Kourovka.«14.3»
