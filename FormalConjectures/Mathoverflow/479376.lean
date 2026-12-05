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
# Mathoverflow 479376

Given two planar convex bodies $K, L \subset \mathbb{R}^2$, neither of which is an ellipse, does
there always exist an invertible affine image $e(K) \subseteq L$ such that no ellipse $E$ satisfies
$e(K) \subseteq E \subseteq L$? And if $K$ and $L$ are centrally symmetric about the origin, can
$e$ be chosen in $\mathrm{GL}_2(\mathbb{R})$?

Both questions have an affirmative answer, which also settles Conjectures 5.2 and 5.5 of Aubrun and
Müller-Hermes (2025) characterizing the Hilbert space factorization property for pairs of real
Banach spaces.

*References:*
- [mathoverflow/479376](https://mathoverflow.net/questions/479376) asked by
  [*Guillaume Aubrun*](https://mathoverflow.net/users/908/guillaume-aubrun)
- [AMH25] G. Aubrun and A. Müller-Hermes, *Limit formulas for norms of tensor power operators*,
  J. Funct. Anal. 289 (2025), no. 10, Paper No. 111113 (`arXiv:2410.23063`), Conjectures 5.2 & 5.5.
-/

@[expose] public section

namespace Mathoverflow479376

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A planar convex body: convex, compact, and with nonempty interior. -/
def IsConvexBody (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A (non-degenerate, closed) planar ellipse: the image of the closed unit disk under an affine
equivalence of `ℝ²`. -/
def IsEllipse (E : Set Plane) : Prop :=
  ∃ e : Plane ≃ᵃ[ℝ] Plane, E = e '' Metric.closedBall (0 : Plane) 1

/-- No ellipse `E` is sandwiched between `K` and `L`. -/
def HasNoEllipseBetween (K L : Set Plane) : Prop :=
  ¬ ∃ E : Set Plane, IsEllipse E ∧ K ⊆ E ∧ E ⊆ L

/-- Central symmetry of a planar set with respect to the origin. -/
def IsOriginSymmetric (K : Set Plane) : Prop :=
  ∀ x : Plane, x ∈ K ↔ -x ∈ K

set_option linter.style.formal_proof_palomar false in
/--
For any two non-elliptical planar convex bodies `K, L ⊂ ℝ²`, there exists an affine equivalence `e`
with `e '' K ⊆ L` and no sandwiched ellipse `e '' K ⊆ E ⊆ L`; if `K` and `L` are origin-symmetric,
there exists a linear equivalence `e` with `e '' K ⊆ L` and no sandwiched ellipse, answering both
parts of [mathoverflow/479376](https://mathoverflow.net/questions/479376) (and Conjecture 5.5 of
Aubrun and Müller-Hermes, 2025) in the affirmative.
-/
@[category research solved, question, AMS 46 47 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-479376/blob/a9aeea2496ceead2e039fa188a9bd35113fe9221/Mathoverflow479376.lean#L3973"]
theorem mathoverflow_479376 :
    (∀ K L : Set Plane, IsConvexBody K → IsConvexBody L → ¬ IsEllipse K → ¬ IsEllipse L →
      ∃ e : Plane ≃ᵃ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L) ∧
    (∀ K L : Set Plane, IsConvexBody K → IsConvexBody L → ¬ IsEllipse K → ¬ IsEllipse L →
      IsOriginSymmetric K → IsOriginSymmetric L →
      ∃ e : Plane ≃ₗ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L) := by
  sorry

end Mathoverflow479376
