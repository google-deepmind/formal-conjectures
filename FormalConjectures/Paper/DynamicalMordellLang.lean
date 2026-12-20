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
# Dynamical Mordell–Lang

*Reference:* Xie, *Around the dynamical Mordell–Lang conjecture*, Introduction.
[arXiv:2307.05885](https://arxiv.org/pdf/2307.05885).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace DynamicalMordellLang

universe u

/-- For a self-morphism of a quasiprojective variety in characteristic zero, the
return times to a closed subvariety form a finite union of arithmetic progressions.
A progression with step zero is a singleton. -/
@[category research open, AMS 11 14 37]
theorem dynamical_mordell_lang {K : Type u} [Field K] [CharZero K]
    (X : Scheme.{u}) (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p] [GeometricallyIntegral p]
    (N : ℕ) (i : X ⟶ ℙ(Fin (N + 1); Spec (.of K))) [IsImmersion i]
    (hi : (i ≫ ProjectiveSpace.toBase _ _) = p)
    (f : X ⟶ X) (hf : (f ≫ p) = p)
    (x : Spec (.of K) ⟶ X) (hx : (x ≫ p) = 𝟙 _)
    (V : Set X) (hV : IsClosed V) :
    ∃ (r : ℕ) (a b : Fin r → ℕ),
      {n | (f : X → X)^[n] (x (IsLocalRing.closedPoint K)) ∈ V} =
        ⋃ j, {n | ∃ k : ℕ, n = a j + b j * k} := by
  sorry

end DynamicalMordellLang
