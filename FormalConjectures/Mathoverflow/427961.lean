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
# Does $2^{\aleph_0} \to [\aleph_1]^2_3$ require a weakly inaccessible continuum?

*References:*
- [mathoverflow/427961](https://mathoverflow.net/questions/427961)
  asked by user [*Todd Eisworth*](https://mathoverflow.net/users/18128/todd-eisworth)
- S. Shelah, *Was Sierpinski right? I*, Israel J. Math. **62** (1988), 355–380,
  [doi:10.1007/BF02783304](https://doi.org/10.1007/BF02783304), where
  $2^{\aleph_0} \to [\aleph_1]^2_3$ is shown consistent relative to a measurable cardinal.
- S. Shelah, *Consistency of square bracket partition relation*,
  [arXiv:2601.02923](https://arxiv.org/abs/2601.02923).

$\kappa \to [\theta]^2_\tau$ means: whenever the $2$-element subsets of a set of size $\kappa$ are
coloured with $\tau$ colours, there is a set $H$ of size $\theta$ on which the colouring omits at
least one colour. Sierpiński showed $2^{\aleph_0} \not\to [\aleph_1]^2_2$.

We take $\mathbb{R}$ as the set of size $2^{\aleph_0}$; the pairs $\{x, y\}$, $x \neq y$, are the
off-diagonal elements of `Sym2 ℝ`.
-/

@[expose] public section

namespace Mathoverflow427961

open Cardinal

/-- $2^{\aleph_0} \to [\aleph_1]^2_3$: every $3$-colouring of the pairs of reals omits a colour on
some set of size $\aleph_1$. -/
def ContinuumArrow : Prop :=
  ∀ c : Sym2 ℝ → Fin 3, ∃ H : Set ℝ, #H = ℵ₁ ∧
    ∃ k : Fin 3, ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) ≠ k

/-- A weakly inaccessible cardinal: an uncountable regular limit cardinal. -/
def IsWeaklyInaccessible (κ : Cardinal) : Prop :=
  ℵ₀ < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ

@[category test, AMS 3]
theorem not_isWeaklyInaccessible_aleph0 : ¬ IsWeaklyInaccessible ℵ₀ :=
  fun h => lt_irrefl _ h.1

/--
Does $2^{\aleph_0} \to [\aleph_1]^2_3$ imply that $2^{\aleph_0}$ is weakly inaccessible?
-/
@[category research open, question, AMS 3]
theorem continuumArrow_imp_weaklyInaccessible :
    ContinuumArrow → IsWeaklyInaccessible 𝔠 := by
  sorry

end Mathoverflow427961
