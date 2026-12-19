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
# Colouring the odd distance graph

The *odd distance graph* $\mathcal{O}$ has the points of the plane $\mathbb{R}^2$ as vertices,
two points being adjacent when their distance is an odd integer. Rosenfeld asked whether its
chromatic number is infinite. Davies proved that it is: every colouring of the plane with
finitely many colours has two points of the same colour at an odd distance [Da24].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/coloring_the_odd_distance_graph)
* [GRS74] Graham, R. L., Rothschild, B. L., Straus, E. G. (1974). "Are there $n + 2$ points in
  $E^n$ with odd integral distances?" *Amer. Math. Monthly* 81, pp. 21--25.
* [FKW90] Furstenberg, H., Katznelson, Y., Weiss, B. (1990). "Ergodic theory and configurations
  in sets of positive density." In *Mathematics of Ramsey Theory*, Springer, pp. 184--198.
* [AMRSS09] Ardal, H., Maňuch, J., Rosenfeld, M., Shelah, S., Stacho, L. (2009). "The
  odd-distance plane graph." *Discrete Comput. Geom.* 42, pp. 132--141.
* [St09] Steinhardt, J. (2009). "On coloring the odd-distance graph." *Electron. J. Combin.* 16,
  N12. [arXiv:0908.1452](https://arxiv.org/abs/0908.1452)
* [Da24] Davies, J. (2024). "Odd distances in colourings of the plane." *Geom. Funct. Anal.* 34,
  pp. 19--31. [arXiv:2209.15598](https://arxiv.org/abs/2209.15598)
-/

@[expose] public section

open SimpleGraph
open scoped EuclideanGeometry

namespace OddDistanceGraph

/-- The odd distance graph $\mathcal{O}$: the vertices are the points of $\mathbb{R}^2$, and two
points are adjacent when their distance is an odd integer. -/
abbrev oddDistanceGraph : SimpleGraph (Set.univ : Set ℝ²) :=
  DistancePlaneGraph {d : ℝ | ∃ n : ℕ, Odd n ∧ d = n} Set.univ

/-- Two points of the plane are adjacent in $\mathcal{O}$ exactly when their distance is an odd
integer; such points are automatically distinct. -/
@[category API, AMS 5 52]
theorem oddDistanceGraph_adj {x y : (Set.univ : Set ℝ²)} :
    oddDistanceGraph.Adj x y ↔ ∃ n : ℕ, Odd n ∧ dist x y = n := by
  refine ⟨fun h => h.2, fun ⟨n, hn, h⟩ => ⟨?_, n, hn, h⟩⟩
  rintro rfl
  rw [_root_.dist_self, eq_comm, Nat.cast_eq_zero] at h
  subst h
  exact absurd hn (by decide)

/--
**Colouring the odd distance graph.** Is the chromatic number of the odd distance graph
$\mathcal{O}$ infinite?

Yes: every colouring of the plane with finitely many colours has two points of the same colour
at an odd distance [Da24].
-/
@[category research solved, question, AMS 5 52]
theorem odd_distance_graph_chromaticNumber : oddDistanceGraph.chromaticNumber = ⊤ := by
  sorry

/-- No four points of the plane have pairwise odd distances, so $\mathcal{O}$ contains no
$K_4$ [GRS74]. This was also a problem on the 1993 Putnam exam. -/
@[category research solved, AMS 5 52]
theorem odd_distance_graph_chromaticNumber.variants.cliqueFree_four :
    oddDistanceGraph.CliqueFree 4 := by
  sorry

/-- The odd distance graph is not $4$-colourable, so $\chi(\mathcal{O}) \ge 5$ [AMRSS09]. -/
@[category research solved, AMS 5 52]
theorem odd_distance_graph_chromaticNumber.variants.not_colorable_four :
    ¬ oddDistanceGraph.Colorable 4 := by
  sorry

/-- Is there a proper colouring of $\mathcal{O}$ with finitely many colours whose colour classes
are Lebesgue measurable? No: every Lebesgue measurable set of positive upper density contains
all sufficiently large distances [FKW90], [St09]. -/
@[category research solved, question, AMS 5 52]
theorem odd_distance_graph_chromaticNumber.variants.measurable :
    ¬ ∃ (k : ℕ) (c : ℝ² → Fin k), (∀ i, MeasureTheory.NullMeasurableSet (c ⁻¹' {i})) ∧
      ∀ x y : ℝ², (∃ n : ℕ, Odd n ∧ dist x y = n) → c x ≠ c y := by
  sorry

end OddDistanceGraph
