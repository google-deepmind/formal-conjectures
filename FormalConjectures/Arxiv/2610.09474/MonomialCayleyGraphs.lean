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
# Coloring monomial Cayley graphs

For a complex number `α` of modulus one, the monomial Cayley graph `Γ_α` has the ring `ℤ[α]` as its
vertex set, and two vertices are adjacent when their difference is `±αⁿ` for some `n ≥ 0`. Every
edge has length one, so `Γ_α` is a unit-distance graph in the plane.

The paper shows that `χ(Γ_α) ≤ 4` when `α` is algebraic and not an algebraic integer, and that
`χ(Γ_α) ≤ 3` when the primitive integer minimal polynomial of `α` has leading coefficient at least
three. It conjectures that three colors suffice for every algebraic `α` that is not an algebraic
integer, and that four colors suffice for every `α` of modulus one.

*Reference:* [arxiv/2610.09474](https://arxiv.org/abs/2610.09474)
**Coloring Monomial Cayley Graphs: The One-Parameter Case**
by *Jonathan Davidson*
-/

@[expose] public section

namespace Arxiv.«2610.09474»

open SimpleGraph

/-- The monomial Cayley graph `Γ_α`: the vertices are the elements of `ℤ[α]`, and `u` and `v` are
adjacent when `v - u = ±αⁿ` for some `n : ℕ`. -/
def monomialCayleyGraph (α : ℂ) : SimpleGraph (Algebra.adjoin ℤ {α}) :=
  SimpleGraph.fromRel fun u v => ∃ n : ℕ, (v : ℂ) - u = α ^ n ∨ (v : ℂ) - u = -α ^ n

/--
**Conjecture 4.3** of the paper: if `α` has modulus one and is algebraic but not an algebraic
integer, then `Γ_α` is `3`-colorable.
-/
@[category research open, AMS 5 52]
theorem chromaticNumber_le_three_of_not_isIntegral (α : ℂ) (hα : ‖α‖ = 1)
    (halg : IsAlgebraic ℚ α) (hint : ¬ IsIntegral ℤ α) :
    (monomialCayleyGraph α).chromaticNumber ≤ 3 := by
  sorry

/--
**Conjecture 4.7** of the paper: if `α` has modulus one, then `Γ_α` is `4`-colorable.
-/
@[category research open, AMS 5 52]
theorem chromaticNumber_le_four (α : ℂ) (hα : ‖α‖ = 1) :
    (monomialCayleyGraph α).chromaticNumber ≤ 4 := by
  sorry

end Arxiv.«2610.09474»
