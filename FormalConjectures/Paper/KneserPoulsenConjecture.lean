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
# The Kneser–Poulsen conjecture

Let $p_1, \dots, p_N$ and $q_1, \dots, q_N$ be two configurations of $N$ points in $\mathbb{R}^d$
such that $|q_i - q_j| \le |p_i - p_j|$ for all $1 \le i, j \le N$ (a *contraction*).
Independently conjectured by Poulsen [Po54] (for congruent balls) and Kneser [Kn55] (for general
radii), the Kneser–Poulsen conjecture asserts that for any nonnegative radii $r_1, \dots, r_N$,
$$\operatorname{Vol}_d\!\left(\bigcup_{i=1}^N \overline{B}(q_i, r_i)\right) \le
  \operatorname{Vol}_d\!\left(\bigcup_{i=1}^N \overline{B}(p_i, r_i)\right)$$
and
$$\operatorname{Vol}_d\!\left(\bigcap_{i=1}^N \overline{B}(q_i, r_i)\right) \ge
  \operatorname{Vol}_d\!\left(\bigcap_{i=1}^N \overline{B}(p_i, r_i)\right).$$

Bezdek and Connelly [BeCo02] proved both inequalities in the Euclidean plane ($d = 2$).
The conjecture has been considered open in all dimensions $d \ge 3$, even when all balls have
equal radii. A December 2026 preprint [DKP26] claims both inequalities in every dimension; this
claim has not yet been independently confirmed.

*References:*
- [Po54] E. T. Poulsen, *Problem 10*, Math. Scand. 2 (1954), 346.
- [Kn55] M. Kneser, *Einige Bemerkungen über das Minkowskische Flächenmaß*, Arch. Math. 6 (1955),
  382–390.
- [BeCo02] K. Bezdek and R. Connelly, *Pushing disks apart — the Kneser–Poulsen conjecture in
  the plane*, J. Reine Angew. Math. 553 (2002), 221–236.
  [doi:10.1515/crll.2002.101](https://doi.org/10.1515/crll.2002.101)
- [DKP26] *On the Kneser–Poulsen conjecture via spherical caps*, preprint, December 2026,
  [hexagonmath.org/2612.04790v1](https://hexagonmath.org/2612.04790v1)
-/

@[expose] public section

open MeasureTheory Set

namespace KneserPoulsenConjecture

/-- A configuration `q` of `N` points in `ℝᵈ` is a *contraction* of `p` if all pairwise
Euclidean distances satisfy `dist (q i) (q j) ≤ dist (p i) (p j)`. -/
def IsContraction {d N : ℕ} (p q : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j : Fin N, dist (q i) (q j) ≤ dist (p i) (p j)

/--
**The Kneser–Poulsen conjecture (union form, $d \ge 3$).**

If $q_1, \dots, q_N \in \mathbb{R}^d$ ($d \ge 3$) is a contraction of $p_1, \dots, p_N$, then for
any nonnegative radii $r_1, \dots, r_N$, the $d$-dimensional Lebesgue measure of the union of the
closed balls $\overline{B}(q_i, r_i)$ is at most that of the union of $\overline{B}(p_i, r_i)$.
-/
@[category research open, AMS 52]
theorem kneser_poulsen_union (d : ℕ) (hd : 3 ≤ d) (N : ℕ)
    (p q : Fin N → EuclideanSpace ℝ (Fin d)) (h : IsContraction p q)
    (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    volume (⋃ i : Fin N, Metric.closedBall (q i) (r i)) ≤
      volume (⋃ i : Fin N, Metric.closedBall (p i) (r i)) := by
  sorry

/--
**The Kneser–Poulsen conjecture (intersection form, $d \ge 3$).**

If $q_1, \dots, q_N \in \mathbb{R}^d$ ($d \ge 3$) is a contraction of $p_1, \dots, p_N$, then for
any nonnegative radii $r_1, \dots, r_N$, the $d$-dimensional Lebesgue measure of the intersection
of the closed balls $\overline{B}(q_i, r_i)$ is at least that of the intersection of
$\overline{B}(p_i, r_i)$.
-/
@[category research open, AMS 52]
theorem kneser_poulsen_inter (d : ℕ) (hd : 3 ≤ d) (N : ℕ)
    (p q : Fin N → EuclideanSpace ℝ (Fin d)) (h : IsContraction p q)
    (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) :
    volume (⋂ i : Fin N, Metric.closedBall (p i) (r i)) ≤
      volume (⋂ i : Fin N, Metric.closedBall (q i) (r i)) := by
  sorry

/--
**The Kneser–Poulsen conjecture for congruent balls (union form, $d \ge 3$).**

Even the special case where all balls share a common radius $r > 0$ (Poulsen's original 1954
formulation) has been considered open for all $d \ge 3$.
-/
@[category research open, AMS 52]
theorem kneser_poulsen_union.variants.equal_radii (d : ℕ) (hd : 3 ≤ d) (N : ℕ)
    (p q : Fin N → EuclideanSpace ℝ (Fin d)) (h : IsContraction p q)
    (r : ℝ) (hr : 0 < r) :
    volume (⋃ i : Fin N, Metric.closedBall (q i) r) ≤
      volume (⋃ i : Fin N, Metric.closedBall (p i) r) := by
  sorry

/--
**The Kneser–Poulsen conjecture for congruent balls (intersection form, $d \ge 3$).**
-/
@[category research open, AMS 52]
theorem kneser_poulsen_inter.variants.equal_radii (d : ℕ) (hd : 3 ≤ d) (N : ℕ)
    (p q : Fin N → EuclideanSpace ℝ (Fin d)) (h : IsContraction p q)
    (r : ℝ) (hr : 0 < r) :
    volume (⋂ i : Fin N, Metric.closedBall (p i) r) ≤
      volume (⋂ i : Fin N, Metric.closedBall (q i) r) := by
  sorry

/-- The Lebesgue measure of a closed Euclidean ball is independent of its center. -/
@[category API, AMS 52]
theorem volume_closedBall_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    volume (Metric.closedBall x r) = volume (Metric.closedBall y r) := by
  have h1 : Metric.closedBall x r = (fun z => z + (y - x)) ⁻¹' Metric.closedBall y r := by
    ext z
    simp only [Metric.mem_closedBall, mem_preimage, dist_eq_norm]
    rw [show z + (y - x) - y = z - x by abel]
  rw [h1]
  exact measure_preimage_add_right volume (y - x) (Metric.closedBall y r)

/-- Sanity check: for `N = 0`, both unions are empty and have volume zero. -/
@[category test, AMS 52]
theorem kneser_poulsen_union_zero (d : ℕ)
    (p q : Fin 0 → EuclideanSpace ℝ (Fin d)) (r : Fin 0 → ℝ) :
    volume (⋃ i : Fin 0, Metric.closedBall (q i) (r i)) ≤
      volume (⋃ i : Fin 0, Metric.closedBall (p i) (r i)) := by
  simp

/-- Sanity check: for `N = 1`, a single closed ball has translation-invariant volume, so the
union inequality holds with equality. -/
@[category test, AMS 52]
theorem kneser_poulsen_union_one (d : ℕ)
    (p q : Fin 1 → EuclideanSpace ℝ (Fin d)) (r : Fin 1 → ℝ) :
    volume (⋃ i : Fin 1, Metric.closedBall (q i) (r i)) =
      volume (⋃ i : Fin 1, Metric.closedBall (p i) (r i)) := by
  have hq : (⋃ i : Fin 1, Metric.closedBall (q i) (r i)) = Metric.closedBall (q 0) (r 0) := by
    ext z; simp [Fin.exists_fin_one]
  have hp : (⋃ i : Fin 1, Metric.closedBall (p i) (r i)) = Metric.closedBall (p 0) (r 0) := by
    ext z; simp [Fin.exists_fin_one]
  rw [hq, hp]
  exact volume_closedBall_eq (q 0) (p 0) (r 0)

/-- Sanity check: for `N = 1`, the intersection of one ball has translation-invariant volume. -/
@[category test, AMS 52]
theorem kneser_poulsen_inter_one (d : ℕ)
    (p q : Fin 1 → EuclideanSpace ℝ (Fin d)) (r : Fin 1 → ℝ) :
    volume (⋂ i : Fin 1, Metric.closedBall (p i) (r i)) =
      volume (⋂ i : Fin 1, Metric.closedBall (q i) (r i)) := by
  have hp : (⋂ i : Fin 1, Metric.closedBall (p i) (r i)) = Metric.closedBall (p 0) (r 0) := by
    ext z; simp [Fin.forall_fin_one]
  have hq : (⋂ i : Fin 1, Metric.closedBall (q i) (r i)) = Metric.closedBall (q 0) (r 0) := by
    ext z; simp [Fin.forall_fin_one]
  rw [hp, hq]
  exact volume_closedBall_eq (p 0) (q 0) (r 0)

/-- Sanity check: if `q` is a translate of `p`, then `q` is a contraction of `p` and the
union of the balls has the exact same volume. -/
@[category test, AMS 52]
theorem kneser_poulsen_union_translate (d N : ℕ)
    (p : Fin N → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    (r : Fin N → ℝ) :
    IsContraction p (fun i => p i + v) ∧
      volume (⋃ i : Fin N, Metric.closedBall (p i + v) (r i)) =
        volume (⋃ i : Fin N, Metric.closedBall (p i) (r i)) := by
  refine ⟨fun i j => by simp [dist_add_right], ?_⟩
  have hpre : (⋃ i : Fin N, Metric.closedBall (p i + v) (r i)) =
      (fun z => z + (-v)) ⁻¹' (⋃ i : Fin N, Metric.closedBall (p i) (r i)) := by
    ext z
    simp only [mem_iUnion, Metric.mem_closedBall, mem_preimage, dist_eq_norm]
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · rwa [show z + -v - p i = z - (p i + v) by abel]
    · rwa [show z - (p i + v) = z + -v - p i by abel]
  rw [hpre]
  exact measure_preimage_add_right volume (-v) _

/-- Sanity check: if all centers in `q` collapse to a single point `c` (`N ≥ 1`), then the
union inequality holds in every dimension `d` for arbitrary radii. -/
@[category test, AMS 52]
theorem kneser_poulsen_union_concentric (d N : ℕ) (hN : 0 < N)
    (p : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (r : Fin N → ℝ) :
    volume (⋃ i : Fin N, Metric.closedBall c (r i)) ≤
      volume (⋃ i : Fin N, Metric.closedBall (p i) (r i)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hsub : (⋃ i : Fin N, Metric.closedBall c (r i)) ⊆ Metric.closedBall c (r i₀) :=
    iUnion_subset fun i => Metric.closedBall_subset_closedBall (hi₀ i (Finset.mem_univ i))
  calc
    volume (⋃ i : Fin N, Metric.closedBall c (r i))
      ≤ volume (Metric.closedBall c (r i₀)) := measure_mono hsub
    _ = volume (Metric.closedBall (p i₀) (r i₀)) := volume_closedBall_eq c (p i₀) (r i₀)
    _ ≤ volume (⋃ i : Fin N, Metric.closedBall (p i) (r i)) :=
      measure_mono (subset_iUnion (fun i => Metric.closedBall (p i) (r i)) i₀)

/-- Sanity check: if all centers in `q` collapse to a single point `c` (`N ≥ 1`), then the
intersection inequality holds in every dimension `d` for arbitrary radii. -/
@[category test, AMS 52]
theorem kneser_poulsen_inter_concentric (d N : ℕ) (hN : 0 < N)
    (p : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (r : Fin N → ℝ) :
    volume (⋂ i : Fin N, Metric.closedBall (p i) (r i)) ≤
      volume (⋂ i : Fin N, Metric.closedBall c (r i)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have hsub : Metric.closedBall c (r i₀) ⊆ ⋂ i : Fin N, Metric.closedBall c (r i) :=
    subset_iInter fun i => Metric.closedBall_subset_closedBall (hi₀ i (Finset.mem_univ i))
  calc
    volume (⋂ i : Fin N, Metric.closedBall (p i) (r i))
      ≤ volume (Metric.closedBall (p i₀) (r i₀)) :=
        measure_mono (iInter_subset (fun i => Metric.closedBall (p i) (r i)) i₀)
    _ = volume (Metric.closedBall c (r i₀)) := volume_closedBall_eq (p i₀) c (r i₀)
    _ ≤ volume (⋂ i : Fin N, Metric.closedBall c (r i)) := measure_mono hsub

end KneserPoulsenConjecture
