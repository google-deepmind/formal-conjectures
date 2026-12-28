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
# Lebesgue's universal covering problem

Lebesgue's universal covering problem asks for the convex shape of smallest area in the plane that
can cover every planar set of diameter one. A shape *covers* a set if it contains a congruent copy
of the set, that is, the set may be rotated, translated or reflected to fit inside the shape.

The problem was posed by Henri Lebesgue in a letter to Gyula Pál in 1914. Pál showed that a
regular hexagon circumscribed about a circle of diameter one, with two corners cut off, is a
universal cover of area $2 - 2/\sqrt{3} \approx 0.8453$. The best known upper bound is about
$0.8441$, and the best known lower bound is $0.832$.

The diameter of a set is expressed using $\operatorname{ediam}$, so that unbounded sets have
infinite diameter and are excluded by the condition $\operatorname{ediam} A \le 1$.

*References:*
- [Wikipedia: Lebesgue's universal covering problem](https://en.wikipedia.org/wiki/Lebesgue%27s_universal_covering_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [Pál20] J. Pál, *Über ein elementares Variationsproblem*, Danske Mat.-Fys. Meddelelser III (1920).
-/

@[expose] public section

open EuclideanGeometry MeasureTheory

namespace LebesgueUniversalCovering

/-- `C` is a *universal cover* if every planar set of diameter at most one has a congruent copy
contained in `C`, where congruent copies are images under isometries of the plane (rotations,
translations and reflections). -/
@[category API, AMS 52]
def IsUniversalCover (C : Set ℝ²) : Prop :=
  ∀ A : Set ℝ², Metric.ediam A ≤ 1 → ∃ e : ℝ² ≃ᵢ ℝ², e '' A ⊆ C

/-- The areas of the convex universal covers in the plane. -/
@[category API, AMS 52]
def convexUniversalCoverAreas : Set ENNReal :=
  {v | ∃ C : Set ℝ², Convex ℝ C ∧ IsUniversalCover C ∧ volume C = v}

/-- The minimal area of a convex universal cover for planar sets of diameter one. -/
@[category API, AMS 52]
noncomputable def lebesgueCoveringConstant : ENNReal :=
  sInf convexUniversalCoverAreas

/-- The whole plane is a universal cover. -/
@[category test, AMS 52]
theorem isUniversalCover_univ : IsUniversalCover Set.univ :=
  fun _ _ => ⟨IsometryEquiv.refl ℝ², Set.subset_univ _⟩

/-- Being a universal cover passes to supersets. -/
@[category test, AMS 52]
theorem IsUniversalCover.mono {C D : Set ℝ²} (hC : IsUniversalCover C) (hCD : C ⊆ D) :
    IsUniversalCover D := by
  intro A hA
  obtain ⟨e, he⟩ := hC A hA
  exact ⟨e, he.trans hCD⟩

/-- The closed unit ball is a universal cover: a set of diameter at most one is contained in the
closed ball of radius one around any of its points (or is empty). -/
@[category test, AMS 52]
theorem isUniversalCover_closedBall : IsUniversalCover (Metric.closedBall (0 : ℝ²) 1) := by
  intro A hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨IsometryEquiv.refl ℝ², by simp⟩
  · have hb : Bornology.IsBounded A :=
      Metric.isBounded_iff_ediam_ne_top.2 (ne_top_of_le_ne_top ENNReal.one_ne_top hA)
    refine ⟨IsometryEquiv.vaddConst (-a), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, IsometryEquiv.vaddConst_apply, dist_zero_right, vadd_eq_add,
      ← sub_eq_add_neg, ← dist_eq_norm]
    calc dist x a ≤ Metric.diam A := Metric.dist_le_diam_of_mem hb hx ha
      _ ≤ 1 := by
          rw [Metric.diam]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hA)

/-- A two-point set has diameter equal to the distance between its points; in particular two points
at distance one form a set of diameter one. -/
@[category test, AMS 52]
theorem ediam_pair_points (x y : ℝ²) : Metric.ediam ({x, y} : Set ℝ²) = edist x y :=
  Metric.ediam_pair

/-- The areas of convex universal covers are bounded above by the area of the closed unit disk,
which is a convex universal cover. -/
@[category test, AMS 52]
theorem lebesgueCoveringConstant_le_closedBall :
    lebesgueCoveringConstant ≤ volume (Metric.closedBall (0 : ℝ²) 1) :=
  sInf_le ⟨Metric.closedBall (0 : ℝ²) 1, convex_closedBall _ _, isUniversalCover_closedBall, rfl⟩

def lebesgue_universal_covering_problem.answer : ENNReal := sorry

/--
**Lebesgue's universal covering problem.** What is the minimum area of a convex shape in the plane
that can cover every planar set of diameter one (allowing rotations, translations and
reflections)?
-/
@[category research open, question value, AMS 52]
theorem lebesgue_universal_covering_problem :
    lebesgueCoveringConstant = lebesgue_universal_covering_problem.answer := by
  sorry

end LebesgueUniversalCovering
