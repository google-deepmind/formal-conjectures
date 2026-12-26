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
# Mathoverflow 26330

Stein's conjecture on equidissections of trapezoids: if $T$ is a trapezoid and the ratio $r$ of
the lengths of its parallel sides is algebraic over $\mathbb{Q}$ and has a conjugate over
$\mathbb{Q}$ outside the open right half-plane, then $T$ cannot be dissected into finitely many
triangles of equal area.

The triangles may meet along their boundaries, including at vertices lying inside an edge of
another triangle. Inverting the ratio preserves the condition on conjugates, since
$1/z$ and $z$ have real parts of the same sign.

*References:*
- [mathoverflow/26330](https://mathoverflow.net/questions/26330), asked by user
  [*paul Monsky*](https://mathoverflow.net/users/6214/paul-monsky).
- [MJ08] P. Monsky and C. Jepsen, *Constructing equidissections for certain classes of
  trapezoids*. Discrete Mathematics 308 (2008), 5672–5681.
-/

@[expose] public section

namespace Mathoverflow26330

open MeasureTheory

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The vertices $a, b, c, d$, in cyclic order, form a convex trapezoid with sides $ab$ and
$dc$ parallel. -/
def IsTrapezoid (a b c d : Plane) : Prop :=
  EuclideanGeometry.IsConvexPolygon ![a, b, c, d] ∧ ∃ t : ℝ, 0 < t ∧ c - d = t • (b - a)

/-- The closed triangle with vertices $v_0, v_1, v_2$. -/
def triangle (v : Fin 3 → Plane) : Set Plane :=
  convexHull ℝ (Set.range v)

/-- The set $T$ is a union of finitely many nondegenerate triangles of equal area whose
interiors are pairwise disjoint. -/
def HasEquidissection (T : Set Plane) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ v : Fin n → Fin 3 → Plane,
    (∀ i, AffineIndependent ℝ (v i)) ∧
    (⋃ i, triangle (v i)) = T ∧
    (∀ i j, i ≠ j → Disjoint (interior (triangle (v i))) (interior (triangle (v j)))) ∧
    ∀ i j, volume (triangle (v i)) = volume (triangle (v j))

/-- Is it true that a trapezoid cannot be dissected into triangles of equal area whenever the
ratio of its parallel sides is algebraic and has a conjugate with nonpositive real part? -/
@[category research open, question, AMS 12 52]
theorem mathoverflow_26330 :
    ∀ a b c d : Plane, IsTrapezoid a b c d →
      IsAlgebraic ℚ (dist a b / dist d c) →
      (∃ z : ℂ, Polynomial.aeval z (minpoly ℚ (dist a b / dist d c)) = 0 ∧ z.re ≤ 0) →
      ¬ HasEquidissection (convexHull ℝ {a, b, c, d}) := by
  sorry

end Mathoverflow26330
