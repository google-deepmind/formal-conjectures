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

For a complex number $\alpha$ of modulus one, the monomial Cayley graph $\Gamma_\alpha$ has the ring
$\mathbb{Z}[\alpha]$ as its vertex set, and two vertices are adjacent when their difference is
$\pm \alpha^n$ for some $n \ge 0$. Every edge has length one, so $\Gamma_\alpha$ is a unit-distance
graph in the plane.

The paper shows that $\chi(\Gamma_\alpha) \le 4$ when $\alpha$ is algebraic and not an algebraic
integer, and that $\chi(\Gamma_\alpha) \le 3$ when the primitive integer minimal polynomial of
$\alpha$ has leading coefficient at least three. It conjectures that three colors suffice for every
algebraic $\alpha$ that is not an algebraic integer, and that four colors suffice for every $\alpha$
of modulus one.

*Reference:* [arxiv/2610.09474](https://arxiv.org/abs/2610.09474)
**Coloring Monomial Cayley Graphs: The One-Parameter Case**
by *Jonathan Davidson*
-/

@[expose] public section

namespace Arxiv.«2610.09474»

open SimpleGraph

/-- The monomial Cayley graph $\Gamma_\alpha$: the vertices are the elements of
$\mathbb{Z}[\alpha]$, and `u` and `v` are adjacent when $v - u = \pm \alpha^n$ for some `n : ℕ`. -/
def monomialCayleyGraph (α : ℂ) : SimpleGraph (Algebra.adjoin ℤ {α}) :=
  SimpleGraph.fromRel fun u v => ∃ n : ℕ, (v : ℂ) - u = α ^ n ∨ (v : ℂ) - u = -α ^ n

/--
**Conjecture 4.3** of the paper (disproved): if $\alpha$ has modulus one and is algebraic but not
an algebraic integer, then $\Gamma_\alpha$ is $3$-colorable.

This conjecture is false: letting $y \in (-1/2, 0)$ be a root of
$1 + Y (Y^2 - 4) (Y + 1) (2Y^2 - 3)$ and $\alpha = (y + i\sqrt{4 - y^2}) / 2$, the graph
$\Gamma_\alpha$ is not $3$-colorable (verified in Lean 4 in `PALOMAR-2026-12-25-000121`).
-/
@[category research solved, AMS 5 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000121&version=1"]
theorem chromaticNumber_le_three_of_not_isIntegral :
    ¬ (∀ (α : ℂ), ‖α‖ = 1 → IsAlgebraic ℚ α → ¬ IsIntegral ℤ α →
      (monomialCayleyGraph α).chromaticNumber ≤ 3) := by
  sorry

/--
**Conjecture 4.7** of the paper: if $\alpha$ has modulus one, then $\Gamma_\alpha$ is $4$-colorable.
-/
@[category research open, AMS 5 52]
theorem chromaticNumber_le_four (α : ℂ) (hα : ‖α‖ = 1) :
    (monomialCayleyGraph α).chromaticNumber ≤ 4 := by
  sorry

end Arxiv.«2610.09474»
