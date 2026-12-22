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
# Lam's conjecture on stably free modules over `A[t]`

A module `M` is stably free when `M × R^s` is isomorphic to `R^r` for some `r` and `s`. Lam asked
whether, for a commutative local ring `A`, every stably free module over the polynomial ring
`A[t]` is free.

By Quillen patching, this is the stably free form of the Bass–Quillen problem. Over a field the
statement is Serre's problem, proved by Quillen and Suslin. The local case remains open.

*References:*
- [Lam78] T. Y. Lam, *Serre's Conjecture*, Lecture Notes in Math. **635**, Springer, 1978.
- [Lam06] T. Y. Lam, *Serre's Problem on Projective Modules*, Springer Monographs in Mathematics,
  2006.
-/

@[expose] public section

namespace LamStablyFreeConjecture

/-- A module is stably free if adding a finite free module produces a finite free module. -/
def IsStablyFree (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∃ r s : ℕ, Nonempty ((M × (Fin s → R)) ≃ₗ[R] (Fin r → R))

/-- Every finite free module is stably free. -/
@[category test, AMS 13]
theorem isStablyFree_fin (R : Type) [CommRing R] (n : ℕ) :
    IsStablyFree R (Fin n → R) := by
  refine ⟨n, 0, ⟨?_⟩⟩
  have : Unique (Fin 0 → R) := inferInstance
  exact LinearEquiv.prodUnique

/-- A stably free module is projective. -/
@[category test, AMS 13]
theorem isStablyFree_projective {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] (hM : IsStablyFree R M) : Module.Projective R M := by
  obtain ⟨r, s, ⟨e⟩⟩ := hM
  let i : M →ₗ[R] (Fin r → R) := e.toLinearMap.comp (LinearMap.inl R M (Fin s → R))
  let p : (Fin r → R) →ₗ[R] M := (LinearMap.fst R M (Fin s → R)).comp e.symm.toLinearMap
  refine Module.Projective.of_split i p ?_
  ext m
  simp [i, p]

/-- A stably free module is finitely generated. -/
@[category test, AMS 13]
theorem isStablyFree_finite {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] (hM : IsStablyFree R M) : Module.Finite R M := by
  obtain ⟨r, s, ⟨e⟩⟩ := hM
  let p : (Fin r → R) →ₗ[R] M := (LinearMap.fst R M (Fin s → R)).comp e.symm.toLinearMap
  refine Module.Finite.of_surjective p ?_
  intro m
  exact ⟨e (m, 0), by simp [p]⟩

/-- If the free summand has rank zero, a stably free module is free. -/
@[category test, AMS 13]
theorem isStablyFree_of_rank_zero {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] {r : ℕ} (hM : Nonempty ((M × (Fin 0 → R)) ≃ₗ[R] (Fin r → R))) :
    Module.Free R M := by
  obtain ⟨e⟩ := hM
  have : Unique (Fin 0 → R) := inferInstance
  exact Module.Free.of_equiv
    (e.symm.trans (LinearEquiv.prodUnique (R := R) (M := M) (M₂ := Fin 0 → R)))

/-- Lam's conjecture holds when the base ring is a field. -/
@[category test, AMS 13]
theorem lam_stably_free_field (A : Type) [Field A] (M : Type) [AddCommGroup M]
    [Module (Polynomial A) M] (hM : IsStablyFree (Polynomial A) M) :
    Module.Free (Polynomial A) M := by
  have : Module.Finite (Polynomial A) M := isStablyFree_finite hM
  have : Module.Projective (Polynomial A) M := isStablyFree_projective hM
  have : Module.Flat (Polynomial A) M := inferInstance
  have : Module.IsTorsionFree (Polynomial A) M := inferInstance
  exact Module.free_of_finite_type_torsion_free'

/--
Lam's conjecture. For a commutative local ring `A`, every stably free module over `A[t]` is free.
-/
@[category research open, AMS 13]
theorem lam_stably_free_conjecture :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (M : Type) [AddCommGroup M]
      [Module (Polynomial A) M],
      IsStablyFree (Polynomial A) M → Module.Free (Polynomial A) M := by
  sorry

end LamStablyFreeConjecture
