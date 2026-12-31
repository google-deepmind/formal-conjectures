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
# Mathoverflow 509304: Irrationality of the Hausdorff dimension of the Apollonian gasket

The Apollonian gasket is obtained by starting with mutually tangent circles and repeatedly
filling the gaps with circles tangent to three existing circles. Its Hausdorff dimension is
approximately $1.3056867$. Any two Apollonian gaskets are related by a Möbius transformation,
and they have the same Hausdorff dimension.

We construct the gasket from the integral Descartes quadruple with signed curvatures
$(-1, 2, 2, 3)$. A Descartes reflection replaces one circle of a quadruple by the other circle
tangent to the remaining three. Both the signed curvature $k$ and the product $kc$ of the signed
curvature with the center $c$ transform by the same linear rule.

*References:*
- [mathoverflow/509304](https://mathoverflow.net/questions/509304).
- [Wikipedia, Apollonian gasket](https://en.wikipedia.org/wiki/Apollonian_gasket).
- Asked by [*Stephen McKean*](https://mathoverflow.net/users/146401/stephen-mckean).
-/

@[expose] public section

namespace Mathoverflow509304

/-- An oriented circle, recorded as the pair $(k, kc)$ of its signed curvature $k$ and the
product of $k$ with its center $c$. -/
abbrev OrientedCircle := ℝ × ℂ

/-- The initial Descartes quadruple: the outer unit circle centered at $0$, the circles of
radius $1/2$ centered at $-1/2$ and $1/2$, and the circle of radius $1/3$ centered at
$2i/3$. -/
noncomputable def initial : Fin 4 → OrientedCircle :=
  ![(-1, 0), (2, -1), (2, 1), (3, 2 * Complex.I)]

/-- The Descartes reflection replacing the $i$-th circle by the other circle tangent to the
other three circles of the quadruple. -/
def descartesReflect (Q : Fin 4 → OrientedCircle) (i : Fin 4) : Fin 4 → OrientedCircle :=
  Function.update Q i (2 • (∑ j ∈ Finset.univ.erase i, Q j) - Q i)

/-- The Descartes quadruples generated from the initial quadruple by Descartes reflections. -/
inductive IsQuadruple : (Fin 4 → OrientedCircle) → Prop
  | initial : IsQuadruple Mathoverflow509304.initial
  | reflect {Q : Fin 4 → OrientedCircle} (i : Fin 4) :
      IsQuadruple Q → IsQuadruple (descartesReflect Q i)

/-- The Apollonian gasket: the closure of the union of all circles in the generated packing. -/
noncomputable def gasket : Set ℂ :=
  closure {z : ℂ | ∃ Q : Fin 4 → OrientedCircle, IsQuadruple Q ∧ ∃ i : Fin 4,
    dist z ((Q i).2 / ((Q i).1 : ℂ)) = 1 / |(Q i).1|}

/-- Is the Hausdorff dimension of the Apollonian gasket irrational? -/
@[category research open, question, AMS 11 28]
theorem mathoverflow_509304 :
    ∃ d : ℝ, dimH gasket = ENNReal.ofReal d ∧ Irrational d := by
  sorry

end Mathoverflow509304
