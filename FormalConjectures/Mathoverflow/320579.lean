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
# Mathoverflow 320579: Orbits of rotations on the torus and algebraic varieties

Does there exist a $d$-tuple $\alpha = (\alpha_1, \dots, \alpha_d) \in \mathbb{R}^d$ such that
$1, \alpha_1, \dots, \alpha_d$ are linearly independent over $\mathbb{Q}$, and a proper algebraic
variety $V \subsetneq \mathbb{R}^d$, such that
$(\{n\alpha_1\}, \dots, \{n\alpha_d\}) \in V$ for infinitely many integers $n$?

By Kronecker's theorem the linear independence condition makes the orbit equidistributed in
$[0, 1)^d$, and $V$ has measure zero, so the set of such $n$ has Banach density zero.

*References:*
- [mathoverflow/320579](https://mathoverflow.net/questions/320579)
-/

@[expose] public section

namespace Mathoverflow320579

/--
Does there exist $d$ and $\alpha \in \mathbb{R}^d$ with $1, \alpha_1, \dots, \alpha_d$ linearly
independent over $\mathbb{Q}$, and a proper algebraic variety $V \subsetneq \mathbb{R}^d$, such
that $(\{n \alpha_1\}, \dots, \{n \alpha_d\}) \in V$ for infinitely many integers $n$?
-/
@[category research open, question, AMS 11 14 37]
theorem mathoverflow_320579 :
    ∃ (d : ℕ) (α : Fin d → ℝ),
      LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
      ∃ V : Set (Fin d → ℝ),
        (∃ I : Ideal (MvPolynomial (Fin d) ℝ), I ≠ ⊥ ∧ V = MvPolynomial.zeroLocus ℝ I) ∧
        {n : ℤ | (fun i ↦ Int.fract ((n : ℝ) * α i)) ∈ V}.Infinite := by
  sorry

end Mathoverflow320579
