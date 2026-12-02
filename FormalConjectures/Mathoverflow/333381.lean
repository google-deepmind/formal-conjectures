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
# Mathoverflow 333381

Let $K$ be a field and let $A$ be a connected representation-infinite finite-dimensional
self-injective $K$-algebra admitting an indecomposable finitely generated $\Omega$-periodic left
$A$-module $M$, where $\Omega$ denotes the Heller syzygy operator. Does $A$ necessarily admit
infinitely many pairwise non-isomorphic indecomposable finitely generated $\Omega$-periodic left
$A$-modules?

The question was posed on June 6, 2019, and edited the same day to specify connectedness following a
comment by Jeremy Rickard noting the group-algebra and weakly symmetric case (due to Auslander,
Platzeck, and Reiten, *J. Pure Appl. Algebra* 11, 1977; cf. Benson, *Lecture Notes in Math.* 1081,
1984). The answer is **yes** unconditionally over every field $K$ and every connected
representation-infinite finite-dimensional self-injective $K$-algebra $A$ (with no weak-symmetry,
finite-order Nakayama, or algebraic-closure assumption): $A$ in fact admits finitely generated
indecomposable $\Omega$-periodic left $A$-modules of arbitrarily large $K$-dimension, and dropping
representation-infiniteness yields a complete dichotomy with representation-finite self-injective
algebras whose non-projective finitely generated indecomposable left modules are all
$\Omega$-periodic.

*Reference:* [mathoverflow/333381](https://mathoverflow.net/questions/333381) asked by
[*René Marczinzik*](https://mathoverflow.net/users/61949/mare)
-/

@[expose] public section

namespace Mathoverflow333381

universe u

/-- A ring `A` is connected if it is nontrivial and has no nontrivial central idempotents. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, e * e = e → (∀ a : A, e * a = a * e) → e = 0 ∨ e = 1

/-- A module `M` is indecomposable if it is nontrivial and has no nontrivial direct-sum
decomposition. -/
def IsIndecomposable (A : Type u) [Ring A] (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- `A` is representation-infinite: there exist infinitely many pairwise non-isomorphic finitely
generated indecomposable left `A`-modules. -/
def IsRepInfinite (A : Type u) [Ring A] : Prop :=
  ∃ (Ms : ℕ → Type u) (_ : ∀ i, AddCommGroup (Ms i))
    (_ : ∀ i, Module A (Ms i)) (_ : ∀ i, Module.Finite A (Ms i)),
    (∀ i, IsIndecomposable A (Ms i)) ∧
    ∀ i j, i ≠ j → IsEmpty (Ms i ≃ₗ[A] Ms j)

/-- A finitely generated non-projective `A`-module `M` is `Ω`-periodic if `Ω^d(M) ≃ₗ[A] M` for
some `d ≥ 1`, witnessed by a periodic finitely generated projective resolution of length `d`. -/
def IsOmegaPeriodic (A : Type u) [Ring A] (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  ¬ Module.Projective A M ∧
  ∃ (d : ℕ) (_ : 0 < d)
    (K : Fin (d + 1) → Type u) (_ : ∀ i, AddCommGroup (K i))
    (_ : ∀ i, Module A (K i)) (_ : ∀ i, Module.Finite A (K i))
    (P : Fin d → Type u) (_ : ∀ i, AddCommGroup (P i))
    (_ : ∀ i, Module A (P i)) (_ : ∀ i, Module.Finite A (P i))
    (_ : ∀ i, Module.Projective A (P i))
    (ι : ∀ i : Fin d, K i.succ →ₗ[A] P i)
    (π : ∀ i : Fin d, P i →ₗ[A] K i.castSucc),
    Nonempty (K 0 ≃ₗ[A] M) ∧
    Nonempty (K (Fin.last d) ≃ₗ[A] M) ∧
    ∀ i : Fin d, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

set_option linter.style.formal_proof_palomar false in
/--
Over any field `K` and any connected representation-infinite finite-dimensional left self-injective
`K`-algebra `A`, if `A` admits a finitely generated indecomposable `Ω`-periodic left `A`-module,
then `A` admits infinitely many pairwise non-isomorphic finitely generated indecomposable
`Ω`-periodic left `A`-modules, answering
[mathoverflow/333381](https://mathoverflow.net/questions/333381) in the affirmative.
-/
@[category research solved, question, AMS 16 18, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-333381/blob/fba769f5887a7fe6f2c63600afa892af3493417b/Mathoverflow333381.lean#L6769"]
theorem mathoverflow_333381 :
    ∀ (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]
      [Module.Injective A A],
      IsConnectedRing A →
      IsRepInfinite A →
      (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M),
        IsIndecomposable A M ∧ IsOmegaPeriodic A M) →
      ∃ (Ms : ℕ → Type u) (_ : ∀ i, AddCommGroup (Ms i))
        (_ : ∀ i, Module A (Ms i)) (_ : ∀ i, Module.Finite A (Ms i)),
        (∀ i, IsIndecomposable A (Ms i) ∧ IsOmegaPeriodic A (Ms i)) ∧
        ∀ i j, i ≠ j → IsEmpty (Ms i ≃ₗ[A] Ms j) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Unbounded-dimension strengthening of
[mathoverflow/333381](https://mathoverflow.net/questions/333381): under the same hypotheses, for
every `B : ℕ` there exists a finitely generated indecomposable `Ω`-periodic left `A`-module whose
`K`-dimension strictly exceeds `B`.
-/
@[category research solved, AMS 16 18, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-333381/blob/fba769f5887a7fe6f2c63600afa892af3493417b/Mathoverflow333381.lean#L6739"]
theorem mathoverflow_333381.variants.unbounded_finrank
    (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A] (hconn : IsConnectedRing A) (hinf : IsRepInfinite A)
    (hex : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M),
      IsIndecomposable A M ∧ IsOmegaPeriodic A M)
    (B : ℕ) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Finite A N),
      IsIndecomposable A N ∧ IsOmegaPeriodic A N ∧
      B < @Module.finrank K N _ _ (Module.compHom N (algebraMap K A)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Full representation-type dichotomy accompanying
[mathoverflow/333381](https://mathoverflow.net/questions/333381): for any connected
finite-dimensional left self-injective `K`-algebra `A` admitting a finitely generated indecomposable
`Ω`-periodic left `A`-module, either `A` admits such modules of arbitrarily large `K`-dimension, or
`A` is representation-finite and every non-projective finitely generated indecomposable left
`A`-module is `Ω`-periodic.
-/
@[category research solved, AMS 16 18, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-333381/blob/fba769f5887a7fe6f2c63600afa892af3493417b/Mathoverflow333381.lean#L6824"]
theorem mathoverflow_333381.variants.dichotomy
    (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A] (hconn : IsConnectedRing A)
    (hex : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M),
      IsIndecomposable A M ∧ IsOmegaPeriodic A M) :
    (∀ B : ℕ, ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Finite A N),
      IsIndecomposable A N ∧ IsOmegaPeriodic A N ∧
      B < @Module.finrank K N _ _ (Module.compHom N (algebraMap K A))) ∨
    (¬ IsRepInfinite A ∧
      ∀ (Y : Type u) [AddCommGroup Y] [Module A Y] [Module.Finite A Y],
        IsIndecomposable A Y → ¬ Module.Projective A Y → IsOmegaPeriodic A Y) := by
  sorry

end Mathoverflow333381
