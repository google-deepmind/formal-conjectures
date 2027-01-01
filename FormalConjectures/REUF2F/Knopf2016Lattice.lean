/-
Copyright 2027 The Formal Conjectures Authors.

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
# Lattice Embeddings of Planar Point Sets

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Michael Knopf, Jesse Milzman, Derek Smith, Dantong Zhu, and Dara Zirlin.
Origin: [Lafayette College REU 2014](https://math.lafayette.edu/opportunities/reu/publications/).
Reference: M. Knopf, J. Milzman, D. Smith, D. Zhu, and D. Zirlin, *Lattice Embeddings of Planar
Point Sets*, Discrete Comput. Geom. **56** (2016), 693-710; doi:10.1007/s00454-016-9812-4.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Knopf2016Lattice
/-- The imaginary quadratic field, embedded in the complex plane (Section 2). -/
def quadraticField (D : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I * (√(D : ℝ) : ℂ)}

/-- **Conjecture 1** (Section 5.1). Every integer-sided triangle of characteristic `D` embeds
congruently in the ring of integers of `ℚ(√-D)` if and only if every ideal in that ring has
principal square.

The characteristic is Section 3's `16 * area ^ 2 = D * m ^ 2` with `m > 0`, which excludes
degenerate triangles. -/
@[category research open, AMS 11 52]
theorem conjecture_1 (D : ℕ) (hD : 0 < D) (hsq : Squarefree D) :
    (∀ u v w : ℂ,
      (∃ a : ℕ, dist u v = (a : ℝ)) →
      (∃ b : ℕ, dist v w = (b : ℝ)) →
      (∃ c : ℕ, dist w u = (c : ℝ)) →
      (∃ m > (0 : ℕ),
        4 * ((v - u).re * (w - u).im - (v - u).im * (w - u).re) ^ 2 =
          (D : ℝ) * (m : ℝ) ^ 2) →
      ∃ e : ℂ ≃ᵢ ℂ, ∀ z ∈ ({u, v, w} : Set ℂ),
        ∃ t : NumberField.RingOfIntegers (quadraticField D),
          e z = ((t : quadraticField D) : ℂ)) ↔
    ∀ I : Ideal (NumberField.RingOfIntegers (quadraticField D)),
      (I ^ 2).IsPrincipal := by
  sorry

end REUF2F.Knopf2016Lattice
