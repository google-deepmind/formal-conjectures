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
# Isoperimetric Pentagonal Tilings

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Ping Ngai Chung, Miguel A. Fernandez, Yifei Li, Michael Mara, Frank Morgan,
Isamar Rosa Plata, Niralee Shah, Luis Sordo Vieira, and Elena Wikner.
Origin: Williams College SMALL REU.
Reference: P. N. Chung, M. A. Fernandez, Y. Li, M. Mara, F. Morgan, I. Rosa Plata, N. Shah,
L. Sordo Vieira, and E. Wikner, *Isoperimetric pentagonal tilings*, arXiv:1111.6161.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Chung2012Isoperimetric
open Set Filter MeasureTheory
open scoped ENNReal Real

/-- A polygonal region: a compact region bounded by a simple polygonal loop (Definition 2.1).
Regular closedness excludes lower-dimensional pieces. -/
structure PolygonalRegion where
  /-- The number of sides of the boundary polygon. -/
  sides : ℕ
  three_le : 3 ≤ sides
  /-- The simple polygonal loop bounding the region. -/
  polygon : Polygon ℂ sides
  /-- The compact region as a subset of the plane. -/
  carrier : Set ℂ
  compact : IsCompact carrier
  regularClosed : closure (interior carrier) = carrier
  frontier_eq : frontier carrier = polygon.boundary ℝ
  simpleBoundary : Nonempty (AddCircle (1 : ℝ) ≃ₜ ↥(polygon.boundary ℝ))

/-- **Unnumbered conjecture** (Introduction; remarks after Theorem 3.5). Cairo and Prismatic
pentagons minimize the perimeter ratio even when nonconvex tiles are allowed.

Interfaces are counted once, and no periodicity or edge-to-edge condition is imposed. -/
@[category research open, AMS 52]
theorem nonconvex_perimeter_bound {ι : Type*} (T : ι → PolygonalRegion)
    (hsides : ∀ i, (T i).sides ≤ 5)
    (harea : ∀ i, volume (T i).carrier = 1)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (interior (T i).carrier)
      (interior (T j).carrier))
    (hcover : (⋃ i, (T i).carrier) = univ) :
    ENNReal.ofReal (√(2 + √3)) ≤
      limsup (fun R : ℝ ↦
        (Measure.hausdorffMeasure 1)
          ((⋃ i, frontier (T i).carrier) ∩ Metric.ball (0 : ℂ) R) /
            ENNReal.ofReal (π * R ^ 2)) atTop := by
  sorry

end REUF2F.Chung2012Isoperimetric
