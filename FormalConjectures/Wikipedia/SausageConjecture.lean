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
# Fejes Tóth's Sausage Conjecture

In 1975, László Fejes Tóth conjectured that for every dimension $d \ge 5$ and every finite number
$N \ge 1$ of non-overlapping unit balls in $\mathbb{R}^d$, the volume of the convex hull of the balls
is minimized when their centers are equally spaced at distance $2$ along a straight line segment (a
linear "sausage").

In dimensions $d \in \{2, 3, 4\}$, the linear arrangement fails to be optimal for sufficiently large
$N$ (the *sausage catastrophe*). In high dimensions, Betke, Henk, and Wills (1994) proved the
conjecture for $d \ge 13387$, and Betke and Henk (1998) lowered the threshold to $d \ge 42$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Sausage_conjecture)
- [FT75] L. Fejes Tóth, *Research Problem 13* (in *Research problems*, with A. Hajnal),
  Periodica Mathematica Hungarica **6** (1975), no. 2, 197–199,
  doi:10.1007/BF02018822.
- [BHW94] U. Betke, M. Henk, and J. M. Wills, *Finite and infinite packings*,
  Journal für die reine und angewandte Mathematik **453** (1994), 165–192,
  doi:10.1515/crll.1994.453.165.
- [BH98] U. Betke and M. Henk, *Finite packings of spheres*,
  Discrete & Computational Geometry **19** (1998), no. 2, 197–227,
  doi:10.1007/PL00009341.
-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal Pointwise

namespace SausageConjecture

/-- A configuration of `N` centers in $\mathbb{R}^d$ forms a **unit-sphere packing** if the closed
unit balls centered at those points have pairwise disjoint interiors, equivalently all pairwise
Euclidean distances are at least $2$. -/
def IsUnitSpherePacking {d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  Pairwise fun i j => 2 ≤ dist (c i) (c j)

/-- The convex hull of the unit balls centered at `c`, formulated as the Minkowski sum
$\operatorname{conv}(\operatorname{range} c) + B^d$. -/
def packingHull {d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range c) + Metric.closedBall 0 1

/-- The canonical linear ("sausage") arrangement of `N` unit spheres in $\mathbb{R}^d$, with
centers spaced at distance $2$ along the first coordinate axis: $c_k = 2k e_1$ for $0 \le k < N$
(and all $0$ when $d = 0$). -/
noncomputable def sausageCenters (d N : ℕ) : Fin N → EuclideanSpace ℝ (Fin d) :=
  fun k => WithLp.toLp 2 fun i => if i.val = 0 then 2 * (k.val : ℝ) else 0

/-- The convex hull of the canonical linear sausage of `N` unit spheres in $\mathbb{R}^d$. -/
def sausageHull (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  packingHull (sausageCenters d N)

/-- The $d$-dimensional Lebesgue volume $\kappa_d = \operatorname{Vol}_d(B^d)$ of the closed
Euclidean unit ball in $\mathbb{R}^d$. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- The Steiner volume formula $\kappa_d + 2(N - 1)\kappa_{d-1}$ for a touching linear sausage of
$N \ge 1$ unit balls in $\mathbb{R}^d$ ($d \ge 1$). -/
noncomputable def sausageVolume (d N : ℕ) : ℝ≥0∞ :=
  unitBallVolume d + (2 * (N - 1) : ℕ) * unitBallVolume (d - 1)

/-- Sanity check: for $d \ge 1$, the canonical sausage centers form a unit-sphere packing. -/
@[category test, AMS 52]
theorem isUnitSpherePacking_sausageCenters (d N : ℕ) (hd : 1 ≤ d) :
    IsUnitSpherePacking (sausageCenters d N) := by
  sorry

/-- The Minkowski sum `packingHull c` coincides with the convex hull of the union of closed unit
balls centered at `c`. -/
@[category API, AMS 52]
theorem packingHull_eq_convexHull_iUnion {d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) :
    packingHull c = convexHull ℝ (⋃ i, Metric.closedBall (c i) 1) := by
  sorry

/-- For $d \ge 1$ and $N \ge 1$, the volume of the canonical linear sausage equals
$\kappa_d + 2(N - 1)\kappa_{d-1}$. -/
@[category API, AMS 52]
theorem volume_sausageHull (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    volume (sausageHull d N) = sausageVolume d N := by
  sorry

/--
**Fejes Tóth's Sausage Conjecture** [FT75]: For every dimension $d \ge 5$ and every finite number
$N \ge 1$ of non-overlapping unit spheres in $\mathbb{R}^d$, the convex hull of the spheres has
volume at least that of the touching linear sausage $\kappa_d + 2(N - 1)\kappa_{d-1}$.
-/
@[category research open, AMS 52]
theorem sausage_conjecture (d N : ℕ) (hd : 5 ≤ d) (hN : 1 ≤ N)
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (hc : IsUnitSpherePacking c) :
    volume (sausageHull d N) ≤ volume (packingHull c) := by
  sorry

/--
**Betke–Henk Theorem** [BH98]: Fejes Tóth's Sausage Conjecture holds for every dimension
$d \ge 42$.
-/
@[category research solved, AMS 52]
theorem sausage_conjecture.variants.betke_henk (d N : ℕ) (hd : 42 ≤ d) (hN : 1 ≤ N)
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (hc : IsUnitSpherePacking c) :
    volume (sausageHull d N) ≤ volume (packingHull c) := by
  sorry

/--
**Sausage Catastrophe** (Fejes Tóth [FT75]; Wills; Gandini–Wills; Gandini–Zucco): In dimensions
$d \in \{2, 3, 4\}$, the linear sausage does not minimize convex-hull volume; for each such $d$,
there exists a finite unit-sphere packing of $N \ge 1$ spheres with strictly smaller convex-hull
volume than the $N$-sphere linear sausage.
-/
@[category research solved, AMS 52]
theorem sausage_conjecture.variants.catastrophe_dim_two_to_four
    (d : ℕ) (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    ∃ N ≥ 1, ∃ c : Fin N → EuclideanSpace ℝ (Fin d),
      IsUnitSpherePacking c ∧ volume (packingHull c) < volume (sausageHull d N) := by
  sorry

end SausageConjecture
