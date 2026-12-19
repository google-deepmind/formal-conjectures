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
# Fuglede's conjecture in dimensions 1 and 2

*References:*
- [Fuglede's conjecture](https://en.wikipedia.org/wiki/Fuglede%27s_conjecture)
- [Zh26] [Zhang, Tao, *Both directions of Fuglede's conjecture fail in dimension two*,
  arXiv:2607.15632 (2026)](https://arxiv.org/abs/2607.15632)
-/

@[expose] public section

namespace Fuglede

open MeasureTheory

/--
**Fuglede's conjecture** in dimension `n`: A bounded subset of ℝ^n with positive Lebesgue measure is spectral iff it tiles ℝ^n by translation.
-/
def FugledeConjectureFor (n : ℕ) : Prop :=
  ∀ Ω : Set (Fin n → ℝ),
    Bornology.IsBounded Ω → MeasurableSet Ω → 0 < volume Ω →
      (isSpectral Ω ↔ tilesByTranslation Ω)

/--
**Fuglede's conjecture** in one dimension: A bounded subset of ℝ with positive Lebesgue measure is spectral iff it tiles ℝ by translation.
-/
@[category research open, question, AMS 42 46 47]
theorem FugledeConjecture.variants.dim_1 :
    FugledeConjectureFor 1 := by
  sorry

/--
**Fuglede's conjecture** in two dimensions: A bounded subset of ℝ^2 with positive Lebesgue measure is spectral iff it tiles ℝ^2 by translation.

[Zh26], a July 2026 preprint, announces a negative answer in both directions, from two
explicit $60$-point subsets of $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ lifted to finite
unions of unit squares in $\mathbb{R}^2$. It is not yet published.
-/
@[category research solved, question, AMS 42 46 47,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000071&version=1"]
theorem FugledeConjecture.variants.dim_2 :
    ¬ FugledeConjectureFor 2 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
**Fuglede's conjecture** fails in every dimension $n \geq 3$: for each such $n$ there is a bounded
subset of $\mathbb{R}^n$ with positive Lebesgue measure that is spectral but does not tile
$\mathbb{R}^n$ by translation, or that tiles $\mathbb{R}^n$ by translation but is not spectral.
(Note that counterexamples in lower dimensions would also disprove the conjecture in higher
dimensions.)
-/
@[category research solved, AMS 42 46 47, formal_proof using lean4 at
  "https://github.com/synsis/CanonLeanBridge/blob/affe99b1a63317c82ee51d388142d1a00949022c/proofs/Fuglede_Dim3Plus/Bridge_Fuglede_Dim3Plus.lean#L310"]
theorem FugledeConjecture.variants.dim_3_or_higher (n : ℕ) (hn : 3 ≤ n) :
    ¬ FugledeConjectureFor n := by
  sorry

end Fuglede
