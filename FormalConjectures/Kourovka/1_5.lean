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
# Problem 1.5

by L. A. Bokut'

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 1.5.

Mal'cev (1937) showed that not every associative domain embeds into a division ring.
Problem 1.5 asks whether such a domain can arise as the integral group ring $\mathbb{Z}[G]$
of a group $G$.
-/

@[expose] public section

namespace Kourovka.«1.5»

/--
Does there exist a group $G$ whose integral group ring $\mathbb{Z}[G]$ has no zero divisors,
yet cannot be embedded into any division ring?
-/
@[category research open, question, AMS 16 20]
theorem kourovka_1_5 :
    ∃ (G : Type) (_ : Group G),
      NoZeroDivisors (MonoidAlgebra ℤ G) ∧
      ∀ (D : Type) [DivisionRing D] (f : MonoidAlgebra ℤ G →+* D),
        ¬ Function.Injective f := by
  sorry

/-- Any abelian group $G$ whose integral group ring $\mathbb{Z}[G]$ has no zero divisors
embeds into its field of fractions. -/
@[category textbook, AMS 16 20]
theorem commGroup_embeds_in_divisionRing (G : Type) [CommGroup G]
    [NoZeroDivisors (MonoidAlgebra ℤ G)] :
    ∃ (D : Type) (_ : DivisionRing D) (f : MonoidAlgebra ℤ G →+* D),
      Function.Injective f := by
  have : IsDomain (MonoidAlgebra ℤ G) := NoZeroDivisors.to_isDomain _
  exact ⟨FractionRing (MonoidAlgebra ℤ G), inferInstance,
    algebraMap (MonoidAlgebra ℤ G) (FractionRing (MonoidAlgebra ℤ G)),
    IsFractionRing.injective (MonoidAlgebra ℤ G) (FractionRing (MonoidAlgebra ℤ G))⟩

/-- Base case: the trivial group has group ring $\mathbb{Z}[\{1\}] \cong \mathbb{Z}$,
which has no zero divisors and embeds into $\mathbb{Q}$. -/
@[category test, AMS 16 20]
theorem trivial_group_embeds_in_rat :
    NoZeroDivisors (MonoidAlgebra ℤ Unit) ∧
    ∃ (f : MonoidAlgebra ℤ Unit →+* ℚ), Function.Injective f := by
  let f : MonoidAlgebra ℤ Unit →+* ℤ :=
    (MonoidAlgebra.lift ℤ ℤ Unit (1 : Unit →* ℤ)).toRingHom
  have hsingle : ∀ x : MonoidAlgebra ℤ Unit, MonoidAlgebra.single () (x.coeff ()) = x := fun x => by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro u
    cases u
    simp
  have hf_inj : Function.Injective f := fun x y hxy => by
    have hx : f x = x.coeff () := by
      conv_lhs => rw [← hsingle x]
      simp [f]
    have hy : f y = y.coeff () := by
      conv_lhs => rw [← hsingle y]
      simp [f]
    rw [← hsingle x, ← hsingle y, ← hx, ← hy, hxy]
  refine ⟨?_, (Int.castRingHom ℚ).comp f, Int.cast_injective.comp hf_inj⟩
  constructor
  intro x y hxy
  have h : f x * f y = 0 := by rw [← map_mul, hxy, map_zero]
  rcases mul_eq_zero.mp h with hx | hy
  · exact Or.inl (hf_inj (by simpa using hx))
  · exact Or.inr (hf_inj (by simpa using hy))

end Kourovka.«1.5»
