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
# Podewski's conjecture

A field $K$ is minimal if every subset of $K$ that is first-order definable with parameters from
$K$, in the language of rings, is finite or cofinite. Podewski's conjecture says that every infinite
minimal field is algebraically closed.

Wagner proved the conjecture in positive characteristic. The characteristic-zero case remains open.
A December 2026 preprint proves the conjecture for bounded fields and states that the general
characteristic-zero case is still open.

*References:*
- [Po73] K.-P. Podewski, *Minimale Ringe*, Math.-Phys. Semesterber. **22** (1973), 193–197.
- [Wa00] F. O. Wagner, *Minimal fields*, J. Symbolic Logic **65** (2000), 1833–1835.
- [KTW11] K. Krupiński, P. Tanović and F. O. Wagner, *Around Podewski's conjecture*, Fund. Math.
  **213** (2011), 109–118.
- [CFTY26] G. Conant, J. Freitag, C. Terry and J. Ye, *Progress on the stable fields conjecture*,
  2026. arXiv:2611.31356.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring

namespace PodewskiMinimalFieldConjecture

/-- A subset of a field is definable with parameters from the field, in the language of rings. -/
def IsDefinableSubset (K : Type*) [Field K] (s : Set K) : Prop :=
  letI := compatibleRingOfRing K
  (Set.univ : Set K).Definable₁ Language.ring s

/-- A field is minimal if every definable subset is finite or cofinite. -/
def IsMinimalField (K : Type*) [Field K] : Prop :=
  ∀ s : Set K, IsDefinableSubset K s → s.Finite ∨ sᶜ.Finite

/-- The empty set is definable in the language of rings. -/
@[category test, AMS 3]
theorem isDefinableSubset_empty (K : Type*) [Field K] : IsDefinableSubset K ∅ := by
  let := compatibleRingOfRing K
  change (Set.univ : Set K).Definable₁ Language.ring ∅
  rw [Set.Definable₁]
  have hset : {x : Fin 1 → K | x 0 ∈ (∅ : Set K)} = ∅ := by
    ext x
    simp
  rw [hset]
  exact Set.definable_empty

/-- The whole field is definable in the language of rings. -/
@[category test, AMS 3]
theorem isDefinableSubset_univ (K : Type*) [Field K] : IsDefinableSubset K Set.univ := by
  let := compatibleRingOfRing K
  change (Set.univ : Set K).Definable₁ Language.ring Set.univ
  rw [Set.Definable₁]
  have hset : {x : Fin 1 → K | x 0 ∈ (Set.univ : Set K)} = Set.univ := by
    ext x
    simp
  rw [hset]
  exact Set.definable_univ

/-- Every singleton is definable in the language of rings. -/
@[category test, AMS 3]
theorem isDefinableSubset_singleton (K : Type*) [Field K] (a : K) :
    IsDefinableSubset K {a} := by
  let := compatibleRingOfRing K
  exact Set.Definable.singleton_of_mem Language.ring (Set.mem_univ a)

/-- Every finite field is minimal. -/
@[category test, AMS 3]
theorem isMinimalField_of_finite (K : Type*) [Field K] [Finite K] : IsMinimalField K := by
  intro s _
  exact Or.inl s.toFinite

/-- The field of real numbers is not algebraically closed. -/
@[category test, AMS 3]
theorem not_isAlgClosed_real : ¬ IsAlgClosed ℝ := by
  intro h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial ℝ) (by
    rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl,
      Polynomial.degree_X_pow_add_C (by norm_num : 0 < 2)]
    decide)
  have hx' : x ^ 2 + 1 = 0 := by
    simpa [Polynomial.IsRoot] using hx
  nlinarith [sq_nonneg x]

/--
Podewski's conjecture in characteristic zero. Every infinite minimal field of characteristic zero
is algebraically closed.
-/
@[category research open, AMS 3]
theorem podewski_minimal_field_conjecture (K : Type*) [Field K] [Infinite K] [CharZero K]
    (_h : IsMinimalField K) : IsAlgClosed K := by
  sorry

end PodewskiMinimalFieldConjecture
