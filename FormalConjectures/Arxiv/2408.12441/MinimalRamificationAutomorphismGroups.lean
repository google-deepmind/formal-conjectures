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
# Automorphism groups of finite extensions and the minimal ramification problem

Entin asks, for a number field $F$ and a finite group $G$, for a finite extension $K / F$ with
$\mathrm{Aut}(K/F) \cong G$ that is ramified at as few places of $F$ as possible. Places are
finite primes and infinite places. The conjecture is that one place always suffices. Entin
proves this assuming Schinzel's Hypothesis H, and proves the bound $4 [F : \mathbb{Q}]$
unconditionally.

*Reference:* [Automorphism Groups of Finite Extensions of Fields and the Minimal Ramification Problem](https://arxiv.org/abs/2408.12441)

**Automorphism Groups of Finite Extensions of Fields and the Minimal Ramification Problem**
by *Alexei Entin*
-/

@[expose] public section

open scoped NumberField
open NumberField

namespace Arxiv.«2408.12441»

/-- The number of places of $F$ that are ramified in $K$: finite primes of $\mathcal O_F$
and infinite places of $F$. -/
noncomputable def ramifiedPlaces (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] : ℕ∞ :=
  {p : Ideal (𝓞 F) | p ≠ ⊥ ∧ p.IsPrime ∧ ¬ Algebra.IsUnramifiedIn (𝓞 K) p}.encard +
    {w : InfinitePlace F | ¬ w.IsUnramifiedIn K}.encard

/-- **Conjecture 1.1.** For every number field $F$ and finite group $G$, there is a finite
extension $K / F$ with $\mathrm{Aut}(K/F) \cong G$ that is ramified over at most one place
of $F$. -/
@[category research open, AMS 11 12]
theorem exists_extension_ramified_at_most_one_place (F : Type) [Field F] [NumberField F]
    (G : Type) [Group G] [Finite G] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Module.Finite F K),
      Nonempty ((K ≃ₐ[F] K) ≃* G) ∧
        haveI := NumberField.of_module_finite F K
        ramifiedPlaces F K ≤ 1 := by
  sorry

end Arxiv.«2408.12441»
