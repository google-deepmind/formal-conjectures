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
# Local planar sections of a surface are circles, then the surface is a sphere?

*Reference:* [mathoverflow/315804](https://mathoverflow.net/questions/315804)
asked by user [*sciona*](https://mathoverflow.net/users/74787/sciona)

Let $S$ be a compact connected $(n-1)$-dimensional surface in $\mathbb{R}^n$ such that every
$p \in S$ has a neighbourhood $V_p$ with $\Sigma \cap S$ a circle for every $2$-plane $\Sigma$
with $\Sigma \cap S \subseteq V_p$. Is $S$ a sphere? If all planar sections were circles, this
would follow from a maximum diameter argument.

Conventions:
* $n \ge 3$. For $n = 2$ the only $2$-plane is the whole plane and the hypothesis is vacuous.
* A surface is a smooth embedded hypersurface: locally the zero set of a smooth function with
  nonzero derivative.
* A circle is a round circle in $\Sigma$. With topological circles the answer is clearly no:
  small plane sections of an ellipsoid are topological circles.
* The condition is required only for planes meeting $S$ in at least two points. Planes missing
  $S$ or tangent to it at one point would otherwise violate the hypothesis even for a sphere.
-/

@[expose] public section

namespace Mathoverflow315804

open scoped ContDiff Topology

/-- `S` is a smooth embedded hypersurface of `ℝⁿ`: near each of its points it is the zero set of a
`C^∞` function with nonzero derivative there. -/
def IsSmoothHypersurface {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ S, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ p ∈ U ∧
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ F ∧ fderiv ℝ F p ≠ 0 ∧
      S ∩ U = {x | x ∈ U ∧ F x = 0}

/-- `T` is a round circle in the plane `P`: the points of `P` at distance `r > 0` from a centre
`c ∈ P`. -/
def IsRoundCircleIn {n : ℕ} (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (T : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ c ∈ P, ∃ r : ℝ, 0 < r ∧ T = {x | x ∈ P ∧ dist x c = r}

/-- The local plane-section hypothesis: every `p ∈ S` has a neighbourhood `V` such that every
`2`-plane `P` whose intersection with `S` lies in `V` and has at least two points meets `S` in a
round circle. -/
def LocalSectionsAreCircles {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ S, ∃ V ∈ 𝓝 p, ∀ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
    Module.finrank ℝ P.direction = 2 →
    (P : Set (EuclideanSpace ℝ (Fin n))) ∩ S ⊆ V →
    ((P : Set (EuclideanSpace ℝ (Fin n))) ∩ S).Nontrivial →
    IsRoundCircleIn P ((P : Set (EuclideanSpace ℝ (Fin n))) ∩ S)

/-- The empty set is a smooth hypersurface. -/
@[category test, AMS 53]
theorem isSmoothHypersurface_empty {n : ℕ} :
    IsSmoothHypersurface (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  simp [IsSmoothHypersurface]

/--
Let $S \subseteq \mathbb{R}^n$, $n \ge 3$, be a compact connected smooth hypersurface such that
every point $p \in S$ has a neighbourhood $V_p$ with $\Sigma \cap S$ a round circle for every
$2$-plane $\Sigma$ such that $\Sigma \cap S \subseteq V_p$ has at least two points. Is $S$ a round
sphere?
-/
@[category research open, question, AMS 53]
theorem eq_sphere_of_localSectionsAreCircles :
    ∀ (n : ℕ), 3 ≤ n → ∀ (S : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact S → IsConnected S → IsSmoothHypersurface S → LocalSectionsAreCircles S →
      ∃ c : EuclideanSpace ℝ (Fin n), ∃ r : ℝ, 0 < r ∧ S = Metric.sphere c r := by
  sorry

end Mathoverflow315804
