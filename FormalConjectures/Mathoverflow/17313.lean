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
# Mathoverflow 17313

Is it possible to dissect the interior of a disk into finitely many (at least two) congruent
pieces, allowing mirror images, such that a neighbourhood of the centre is contained in one of
the pieces?

This is listed as an open problem in Croft, Falconer and Guy, *Unsolved Problems in Geometry*,
Section C6. The weaker question, in which a union of some of the pieces forms a connected
neighbourhood of the centre avoiding the boundary, has an affirmative answer.

*References:*
- [mathoverflow/17313](https://mathoverflow.net/questions/17313), asked by user
  [*sobe86*](https://mathoverflow.net/users/4426/sobe86).
- Joel Haddley and Stephen Worsley, *Infinite families of monohedral disk tilings*,
  [arXiv:1512.03794](https://arxiv.org/abs/1512.03794).
-/

@[expose] public section

namespace Mathoverflow17313

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Can the open unit disk be partitioned into $m \ge 2$ sets, each congruent to the others by
an isometry of the plane (possibly orientation-reversing), such that one of them contains a
neighbourhood of the centre?

This formalizes the unrestricted set-theoretic partition reading: the pieces are arbitrary
subsets of the plane, with no connectedness or measurability assumptions. For the reading in which
every piece is connected, see `mathoverflow_17313.variants.connected`. -/
@[category research open, question, AMS 51 52]
theorem mathoverflow_17313 :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ P : Fin m → Set Plane,
      (⋃ i, P i) = Metric.ball 0 1 ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i j : Fin m, ∃ f : Plane ≃ᵃⁱ[ℝ] Plane, f '' P i = P j) ∧
      ∃ i : Fin m, P i ∈ nhds (0 : Plane) := by
  sorry

/-- Can the open unit disk be partitioned into $m \ge 2$ connected sets, each congruent to the
others by an isometry of the plane (possibly orientation-reversing), such that one of them contains
a neighbourhood of the centre?

This is the variant of `mathoverflow_17313` in which every piece is required to be connected, as
suggested in [mathoverflow/17313](https://mathoverflow.net/questions/17313). -/
@[category research open, question, AMS 51 52]
theorem mathoverflow_17313.variants.connected :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ P : Fin m → Set Plane,
      (⋃ i, P i) = Metric.ball 0 1 ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i j : Fin m, ∃ f : Plane ≃ᵃⁱ[ℝ] Plane, f '' P i = P j) ∧
      (∀ i, IsConnected (P i)) ∧
      ∃ i : Fin m, P i ∈ nhds (0 : Plane) := by
  sorry

end Mathoverflow17313
