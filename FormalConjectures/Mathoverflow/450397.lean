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
# Mathoverflow 450397: A variant of the inverse Galois problem for unramified extensions

For a number field $F$, let $G_{F,\emptyset}$ be the Galois group of the maximal extension of
$F$ unramified at every finite and infinite place. The question asks whether every finite group
$G$ occurs as $G_{F,\emptyset}$ for some number field $F$. This is the analogue, for arbitrary
finite groups, of Ozaki's theorem that every finite $p$-group occurs as the Galois group of the
maximal unramified $p$-extension of some number field.

*References:*
- [mathoverflow/450397](https://mathoverflow.net/questions/450397).
- Asked by [*stupid boy*](https://mathoverflow.net/users/492970/stupid-boy).
-/

@[expose] public section

namespace Mathoverflow450397

open NumberField

/-- A finite intermediate extension $K/F$ inside an algebraic closure of $F$ is unramified
everywhere: it is unramified at all finite primes and all infinite places of $F$. -/
def IsEverywhereUnramified (F : Type) [Field F] [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] : Prop :=
  haveI := NumberField.of_module_finite F K
  (∀ p : Ideal (𝓞 F), p ≠ ⊥ → p.IsPrime → Algebra.IsUnramifiedIn (𝓞 K) p) ∧
    ∀ w : InfinitePlace F, w.IsUnramifiedIn K

/-- The maximal everywhere unramified extension of $F$ inside its algebraic closure: the
compositum of all finite Galois extensions of $F$ unramified at every place. -/
noncomputable def maximalUnramified (F : Type) [Field F] [NumberField F] :
    IntermediateField F (AlgebraicClosure F) :=
  sSup {K | ∃ _ : FiniteDimensional F K,
    IsGalois F K ∧ IsEverywhereUnramified F K}

/-- For every finite group $G$, is there a number field $F$ such that the Galois group of the
maximal everywhere unramified extension of $F$ is isomorphic to $G$? -/
@[category research open, question, AMS 11 12]
theorem mathoverflow_450397 :
    ∀ (G : Type) [Group G] [Finite G],
      ∃ (F : Type) (_ : Field F) (_ : NumberField F),
        Nonempty ((maximalUnramified F ≃ₐ[F] maximalUnramified F) ≃* G) := by
  sorry

end Mathoverflow450397
