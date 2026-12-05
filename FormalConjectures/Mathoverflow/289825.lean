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
# Mathoverflow 289825

Let $R$ be a commutative ring, let $I$ be an ideal of $R$, and let $N$ be a flat $(R / I)$-module.
Beyond the countably presented case (where Lazard's theorem permits lifting a countable directed
system of finite free $(R / I)$-modules), does there always exist a flat $R$-module $F$ such that
$(R / I) \otimes_R F \cong N$ as $(R / I)$-modules?

The answer is no (across all universe pairs `(u, v)`, and with no restriction on the universe of
$F$): over the Boolean ring $A = \prod_{n \in \mathbb{N}} \mathbb{F}_2$, applying a sharp
truncated-polynomial lifting criterion along $A[x]/(x^3) \twoheadrightarrow A[x]/(x^2)$ (with
square-zero principal ideal $I = (x^2)$) to a two-step free resolution of $A / J$ for any maximal
ideal $J \supseteq \bigoplus_{n \in \mathbb{N}} \mathbb{F}_2$ produces a flat $(R / I)$-module
admitting no flat lift to $R$.

*Reference:* [mathoverflow/289825](https://mathoverflow.net/questions/289825) asked by *Fred.Fred*
-/

@[expose] public section

namespace Mathoverflow289825

open TensorProduct

universe u v w

/-- Extension of scalars from some flat module over the original ring gives the
prescribed module, up to linear isomorphism over the quotient ring. -/
def HasFlatLift (R : Type u) [CommRing R] (I : Ideal R)
    (N : Type v) [AddCommGroup N] [Module (R ⧸ I) N] : Prop :=
  ∃ (F : Type (max u v)) (_ : AddCommGroup F) (_ : Module R F),
    Module.Flat R F ∧ Nonempty (((R ⧸ I) ⊗[R] F) ≃ₗ[R ⧸ I] N)

set_option linter.style.formal_proof_palomar false in
/--
Not every flat module `N : Type v` over a quotient `R ⧸ I` of a commutative ring `R : Type u` lifts
to a flat `R`-module `F : Type (max u v)` with `((R ⧸ I) ⊗[R] F) ≃ₗ[R ⧸ I] N`, answering
[mathoverflow/289825](https://mathoverflow.net/questions/289825) in the negative across all
universe pairs `(u, v)`.
-/
@[category research solved, question, AMS 13 16, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-289825/blob/60ad049edde0bb522952478bc398b4e17fc74070/Mathoverflow289825.lean#L2109"]
theorem mathoverflow_289825 :
    ¬ (∀ (R : Type u) [CommRing R] (I : Ideal R)
        (N : Type v) [AddCommGroup N] [Module (R ⧸ I) N],
        Module.Flat (R ⧸ I) N → HasFlatLift R I N) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
There exist a small (`Type 0`) commutative ring `R₀`, an ideal `I₀ : Ideal R₀`, and a flat
`(R₀ ⧸ I₀)`-module `N₀ : Type 0` admitting no flat `R₀`-module lift `F : Type w` in any universe
level `w`.
-/
@[category research solved, AMS 13 16, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-289825/blob/60ad049edde0bb522952478bc398b4e17fc74070/Mathoverflow289825.lean#L2060"]
theorem mathoverflow_289825.variants.arbitrary_lift_universe :
    ∃ (R0 : Type) (_ : CommRing R0) (I0 : Ideal R0)
      (N0 : Type) (_ : AddCommGroup N0) (_ : Module (R0 ⧸ I0) N0),
      Module.Flat (R0 ⧸ I0) N0 ∧
      ∀ (F : Type w) [AddCommGroup F] [Module R0 F],
        Module.Flat R0 F → IsEmpty (((R0 ⧸ I0) ⊗[R0] F) ≃ₗ[R0 ⧸ I0] N0) := by
  sorry

end Mathoverflow289825
