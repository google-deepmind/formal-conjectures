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
# The Harary–Kainen–Schwenk crossing-number conjecture

Harary, Kainen and Schwenk conjectured that the crossing number of the Cartesian product of two
cycles is $\operatorname{cr}(C_m \square C_n) = (m-2)n$ for $3 \le m \le n$. The formula $m(n-2)$
agrees with $(m-2)n$ only when $m = n$. The conjecture is known for $m \le 7$ and for
$n \ge (m+1)(m+2)/2$, which improves the earlier bound $n \ge m(m+1)$ [GS04, Section 9]. The
ordinary crossing number remains open for $8 \le m \le n < (m+1)(m+2)/2$.

*References:*
* [HKS73] Harary, F., Kainen, P. C. and Schwenk, A. J. (1973). "Toroidal graphs with arbitrarily
  high crossing numbers." *Nanta Math.* 6, pp. 58--67.
* [GS04] Glebsky, L. Y. and Salazar, G. (2004). "The crossing number of $C_m \times C_n$ is as
  conjectured for $n \ge m(m+1)$." *J. Graph Theory* 47, pp. 53--72.
* [West](https://www.dwest.web.illinois.edu/openp/index.html), crossing number of $C_m \square C_n$
-/

@[expose] public section

noncomputable section

open SimpleGraph

namespace HararyKainenCrossingNumber

/-- The Euclidean plane. -/
abbrev Plane := ℝ × ℝ

variable {V : Type*} {G : SimpleGraph V}

/-- A drawing of `G` in the plane. Distinct vertices occupy distinct points. Each edge is an
injective continuous curve between its endpoints, and the interior of the curve meets no vertex. -/
structure Drawing (G : SimpleGraph V) where
  pos : V → Plane
  pos_injective : Function.Injective pos
  curve : G.edgeSet → unitInterval → Plane
  curve_continuous : ∀ e, Continuous (curve e)
  curve_injective : ∀ e, Function.Injective (curve e)
  curve_ends : ∀ e : G.edgeSet, s(curve e 0, curve e 1) = e.1.map pos
  interior_avoids_vertices : ∀ e, ∀ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ v, curve e t ≠ pos v

/-- The drawn edge without its endpoints. -/
def edgeInterior {D : Drawing G} (e : G.edgeSet) : Set Plane :=
  D.curve e '' Set.Ioo (0 : unitInterval) 1

/-- Two edge interiors cross transversally at `point` when a local chart carries them to the
coordinate axes. -/
structure ProperCrossing (first second : Set Plane) (point : Plane) : Prop where
  chart_exists : ∃ chart : OpenPartialHomeomorph Plane Plane,
    point ∈ chart.source ∧ chart point = (0, 0) ∧
    chart '' (chart.source ∩ first) = chart.target ∩ {image | image.2 = 0} ∧
    chart '' (chart.source ∩ second) = chart.target ∩ {image | image.1 = 0}

/-- The points at which two distinct edges meet in their interiors. -/
def crossingPoints (D : Drawing G) : Set Plane :=
  {point | ∃ e f : G.edgeSet, e ≠ f ∧ point ∈ edgeInterior (D := D) e ∧
    point ∈ edgeInterior (D := D) f}

/-- A drawing with finitely many crossing points, each a transversal crossing of exactly two
edges. -/
structure AdmissibleDrawing (G : SimpleGraph V) extends Drawing G where
  crossings_finite : (crossingPoints toDrawing).Finite
  crossings_proper : ∀ e f : G.edgeSet, e ≠ f → ∀ point,
    point ∈ edgeInterior (D := toDrawing) e → point ∈ edgeInterior (D := toDrawing) f →
    ProperCrossing (edgeInterior (D := toDrawing) e) (edgeInterior (D := toDrawing) f) point
  no_triples : ∀ e f g : G.edgeSet, e ≠ f → e ≠ g → f ≠ g →
    edgeInterior (D := toDrawing) e ∩ edgeInterior (D := toDrawing) f ∩
      edgeInterior (D := toDrawing) g = ∅

/-- The number of crossing points of an admissible drawing. -/
def crossingCount (D : AdmissibleDrawing G) : ℕ :=
  D.crossings_finite.toFinset.card

/-- The ordinary crossing number, the least number of crossings in an admissible drawing. -/
def crossingNumber (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (@crossingCount V G))

@[category API, AMS 5]
lemma crossingNumber_le_crossingCount (D : AdmissibleDrawing G) :
    crossingNumber G ≤ crossingCount D :=
  Nat.sInf_le ⟨D, rfl⟩

/-- The Cartesian product $C_m \square C_n$ has $mn$ vertices. -/
@[category API, AMS 5]
theorem card_cycleProduct (m n : ℕ) :
    Fintype.card (Fin m × Fin n) = m * n := by
  simp

/-- The two writings of the conjectured value agree on the diagonal. -/
@[category API, AMS 5]
theorem harary_formula_eq_of_eq (m : ℕ) : (m - 2) * m = m * (m - 2) :=
  Nat.mul_comm _ _

/-- The cycle $C_3$ is the complete graph on three vertices. -/
@[category API, AMS 5]
theorem cycleGraph_three_eq_top : cycleGraph 3 = (⊤ : SimpleGraph (Fin 3)) := by
  ext u v
  revert u v
  decide

/--
The Harary–Kainen–Schwenk conjecture: for $3 \le m \le n$, the least number of crossings in an
admissible drawing of $C_m \square C_n$ is $(m-2)n$.
-/
@[category research open, AMS 5]
theorem harary_kainen_schwenk (m n : ℕ) (hm : 3 ≤ m) (hn : m ≤ n) :
    IsLeast (Set.range (@crossingCount (Fin m × Fin n) (cycleGraph m □ cycleGraph n)))
      ((m - 2) * n) := by
  sorry

end HararyKainenCrossingNumber
