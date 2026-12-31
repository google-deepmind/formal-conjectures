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
# The disk covering problem

The *disk covering problem* asks for the smallest radius $r(n)$ such that $n$ disks of radius
$r(n)$ can be arranged so as to cover the closed unit disk.

The exact value of $r(n)$ is known for a few small $n$, for example $r(1) = r(2) = 1$,
$r(3) = \sqrt 3 / 2$, $r(4) = \sqrt 2 / 2$ and $r(7) = 1/2$, but is open in general.

*References:*
- [Wikipedia: Disk covering problem](https://en.wikipedia.org/wiki/Disk_covering_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- R. Kershner, *The number of circles covering a set*, American Journal of Mathematics 61
  (1939), 665–671.
- E. Friedman, *Circles Covering Circles*, https://erich-friedman.github.io/packing/circovcir/
-/

@[expose] public section

open scoped EuclideanGeometry

namespace DiskCoveringProblem

/-- The closed unit disk in the plane. -/
noncomputable def unitDisk : Set ℝ² := Metric.closedBall 0 1

/-- `n` closed disks of radius `r`, with the given centers, cover the closed unit disk. -/
def CoversWith (n : ℕ) (r : ℝ) (c : Fin n → ℝ²) : Prop :=
  unitDisk ⊆ ⋃ i, Metric.closedBall (c i) r

/-- The smallest radius `r` such that `n` disks of radius `r` can cover the closed unit disk. -/
noncomputable def diskCoveringRadius (n : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c : Fin n → ℝ², CoversWith n r c}

/-- The answer to the disk covering problem. -/
def disk_covering_problem.answer : ℕ → ℝ := sorry

/--
**The disk covering problem.** What is the smallest radius $r(n)$ such that $n$ disks of radius
$r(n)$ can cover the closed unit disk?
-/
@[category research open, question value, AMS 52]
theorem disk_covering_problem (n : ℕ) (hn : 1 ≤ n) :
    diskCoveringRadius n = disk_covering_problem.answer n := by
  sorry


/-- The point with coordinates $(a, b)$. -/
@[category API, AMS 52]
def pt (a b : ℝ) : ℝ² := !₂[a, b]

@[category API, AMS 52, simp] theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := rfl
@[category API, AMS 52, simp] theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := rfl

/-- Squared distances in the plane, in coordinates. -/
@[category API, AMS 52]
theorem dist_sq_eq_coords (x y : ℝ²) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Membership in the closed unit disk, in coordinates. -/
@[category API, AMS 52]
theorem mem_unitDisk_iff (x : ℝ²) : x ∈ unitDisk ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
  have h : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq_abs]
  constructor
  · intro hx; nlinarith [norm_nonneg x]
  · intro hx; nlinarith [norm_nonneg x]

/-- The set of admissible radii is bounded below. -/
@[category API, AMS 52]
theorem bddBelow_radii (n : ℕ) :
    BddBelow {r : ℝ | 0 ≤ r ∧ ∃ c : Fin n → ℝ², CoversWith n r c} :=
  ⟨0, fun _ hr => hr.1⟩

/-- An explicit covering by `n` disks of radius `r` gives an upper bound on `r(n)`. -/
@[category API, AMS 52]
theorem diskCoveringRadius_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {c : Fin n → ℝ²}
    (hc : CoversWith n r c) : diskCoveringRadius n ≤ r :=
  csInf_le (bddBelow_radii n) ⟨hr, c, hc⟩

/-! ### One disk -/

/-- A single disk of radius `r < 1` centred at `c` misses one of the two points `(1, 0)` and
`(-1, 0)`. -/
@[category API, AMS 52]
theorem one_disk_misses {r : ℝ} (hr : r < 1) (c : ℝ²) :
    ¬ unitDisk ⊆ Metric.closedBall c r := by
  intro h
  have hp : pt 1 0 ∈ unitDisk := by rw [mem_unitDisk_iff]; simp
  have hm : pt (-1) 0 ∈ unitDisk := by rw [mem_unitDisk_iff]; simp
  have h1 := h hp
  have h2 := h hm
  rw [Metric.mem_closedBall] at h1 h2
  have h3 : dist (pt 1 0) (pt (-1) 0) ≤ 2 * r := by
    calc dist (pt 1 0) (pt (-1) 0) ≤ dist (pt 1 0) c + dist c (pt (-1) 0) := dist_triangle _ _ _
      _ = dist (pt 1 0) c + dist (pt (-1) 0) c := by rw [dist_comm c]
      _ ≤ 2 * r := by linarith
  have h4 : dist (pt 1 0) (pt (-1) 0) ^ 2 = 4 := by rw [dist_sq_eq_coords]; simp; norm_num
  have h5 : 0 ≤ dist (pt 1 0) (pt (-1) 0) := dist_nonneg
  by_cases hr0 : 0 ≤ r
  · nlinarith
  · push Not at hr0
    linarith

/-- One disk covers the unit disk exactly when its radius is at least $1$, so $r(1) = 1$. -/
@[category test, AMS 52]
theorem diskCoveringRadius_one : diskCoveringRadius 1 = 1 := by
  apply le_antisymm
  · apply diskCoveringRadius_le zero_le_one (c := fun _ => 0)
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨0, hx⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, ⟨hr0, c, hc⟩, hr1⟩ := exists_lt_of_csInf_lt
      (s := {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 1 → ℝ², CoversWith 1 r c})
      ⟨1, zero_le_one, fun _ => 0, fun x hx => by simp only [Set.mem_iUnion]; exact ⟨0, hx⟩⟩ hlt
    apply one_disk_misses hr1 (c 0)
    intro x hx
    have := hc hx
    simpa using this




/-- For every `n ≥ 1`, `n` disks of radius $1$ centred at the origin cover the unit disk, so
`r(n) ≤ 1`. -/
@[category test, AMS 52]
theorem diskCoveringRadius_le_one {n : ℕ} (hn : 1 ≤ n) : diskCoveringRadius n ≤ 1 := by
  apply diskCoveringRadius_le zero_le_one (c := fun _ => 0)
  intro x hx
  simp only [Set.mem_iUnion]
  exact ⟨⟨0, hn⟩, hx⟩

end DiskCoveringProblem
