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
# Talagrand's Ultimate Matching Conjecture

Let $N \ge 2$ be an integer and let $(X_i)_{i=1}^N$ and $(Y_i)_{i=1}^N$ be two independent
sequences of i.i.d. uniform random points in the unit square $[0, 1]^2$, with coordinate
components $X_i = (X_i^1, X_i^2)$ and $Y_i = (Y_i^1, Y_i^2)$. A matching is a permutation
$\pi \in S_N$.

**Talagrand's Ultimate Matching Conjecture** [Ta13, Ta21] asks whether there exists a universal
constant $L > 0$ such that for all $\alpha_1, \alpha_2 > 0$ satisfying
$\frac{1}{\alpha_1} + \frac{1}{\alpha_2} = \frac{1}{2}$, with probability at least $1/2$ there
exists a permutation $\pi \in S_N$ such that for both coordinates $j \in \{1, 2\}$,
$$\sum_{i=1}^N \exp\!\left(\left(\sqrt{\frac{N}{\log N}}
  \frac{|X_i^j - Y_{\pi(i)}^j|}{L}\right)^{\alpha_j}\right) \le 2N.$$

Talagrand [Ta13] highlights two special cases:
* The hard endpoint $(\alpha_1, \alpha_2) = (\infty, 2)$, where the first-coordinate bound
  becomes $\max_{i} |X_i^1 - Y_{\pi(i)}^1| \le L \sqrt{\log N / N}$.
* The symmetric quartic case $\alpha_1 = \alpha_2 = 4$, which implies the existence of a single
  matching simultaneously satisfying both the Leighton–Shor minimax bound
  $\max_i d(X_i, Y_{\pi(i)}) \le L (\log N)^{3/4} / \sqrt{N}$ [LS89] and the
  Ajtai–Komlós–Tusnády total-cost bound
  $\sum_i d(X_i, Y_{\pi(i)}) \le L \sqrt{N \log N}$ [AKT84].

A November 2026 unrefereed AI-assisted preprint by Goldman, Grotto, and Trevisan [GGT26] claims
a proof of the fixed-exponent version (with $L = L(\alpha_1, \alpha_2)$) for all finite critical
pairs $\alpha_1, \alpha_2 > 2$ with $1/\alpha_1 + 1/\alpha_2 = 1/2$, together with a disproof at
the hard endpoints $(\infty, 2)$ and $(2, \infty)$. Note that a uniform constant $L$ independent
of $(\alpha_1, \alpha_2)$ implies the $(\infty, 2)$ endpoint with the same constant $L$, so a
refutation of the $(\infty, 2)$ endpoint also refutes the uniform-$L$ formulation while leaving
the fixed-exponent formulation true. Because [GGT26] is an unrefereed preprint whose authors
note that a fully digested version is still in preparation, the open problems below remain tagged
`research open`.

*References:*
* [Ta13] M. Talagrand, *Matchings* (prize problem),
  [matchings.tex](https://michel.talagrand.net/prizes/matchings.tex),
  [matchings.pdf](https://michel.talagrand.net/prizes/matchings.pdf).
* [Ta21] M. Talagrand, *Upper and Lower Bounds for Stochastic Processes: Decomposition
  Theorems*, 2nd ed., Springer (2021), Research Problem 17.1.2,
  [doi:10.1007/978-3-030-82595-9](https://doi.org/10.1007/978-3-030-82595-9).
* [Ta92] M. Talagrand, *Matching random samples in many dimensions*, Ann. Appl. Probab. 2
  (1992), no. 4, 846–856,
  [doi:10.1214/aoap/1177005578](https://doi.org/10.1214/aoap/1177005578).
* [Ta94] M. Talagrand, *Matching theorems and empirical discrepancy computations using
  majorizing measures*, J. Amer. Math. Soc. 7 (1994), no. 2, 455–537.
* [AKT84] M. Ajtai, J. Komlós, and G. Tusnády, *On optimal matchings*, Combinatorica 4 (1984),
  259–264, [doi:10.1007/BF02579135](https://doi.org/10.1007/BF02579135).
* [LS89] T. Leighton and P. Shor, *Tight bounds for minimax grid matching with applications to
  the average case analysis of algorithms*, Combinatorica 9 (1989), no. 2, 161–187,
  [doi:10.1007/BF02124678](https://doi.org/10.1007/BF02124678).
* [GGT26] M. Goldman, F. Grotto, and D. Trevisan, *The Ultimate Matching Theorem*,
  [Hexagon:2611.00294v1](https://hexagonmath.org/2611.00294v1) (2026).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TalagrandMatching

/-! ## Uniform probability measures on $[0, 1]^2$ -/

/-- The uniform probability measure on the unit interval $[0, 1]$. -/
noncomputable def uniformIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The uniform probability measure on the unit square $[0, 1]^2$. -/
noncomputable def uniformSquareMeasure : Measure (ℝ × ℝ) :=
  uniformIntervalMeasure.prod uniformIntervalMeasure

/-- The joint law of two independent sequences $(X_i)_{i=1}^N$ and $(Y_i)_{i=1}^N$ of i.i.d.
uniform random points in $[0, 1]^2$. -/
noncomputable def twoSampleMeasure (N : ℕ) :
    Measure ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) :=
  (Measure.pi fun _ : Fin N => uniformSquareMeasure).prod
    (Measure.pi fun _ : Fin N => uniformSquareMeasure)

@[category API, AMS 60]
instance : IsProbabilityMeasure uniformIntervalMeasure :=
  ⟨by simp [uniformIntervalMeasure]⟩

@[category API, AMS 60]
instance : IsProbabilityMeasure uniformSquareMeasure := by
  unfold uniformSquareMeasure
  infer_instance

@[category API, AMS 60]
instance (N : ℕ) : IsProbabilityMeasure (twoSampleMeasure N) := by
  unfold twoSampleMeasure
  infer_instance

/-! ## Planar Euclidean distance and matching costs -/

/-- The Euclidean distance $d(p, q) = \sqrt{(p_1 - q_1)^2 + (p_2 - q_2)^2}$ in $\mathbb{R}^2$. -/
noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The exponential Orlicz sum along one coordinate for a permutation $\pi \in S_N$:
$$\sum_{i=1}^N \exp\!\left(\left(\sqrt{\frac{N}{\log N}}
  \frac{|x_i - y_{\pi(i)}|}{L}\right)^{\alpha}\right).$$ -/
noncomputable def orliczMatchingSum {N : ℕ} (α L : ℝ) (x y : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, Real.exp ((Real.sqrt ((N : ℝ) / Real.log N) * (|x i - y (π i)| / L)) ^ α)

/-- The total Euclidean cost $\sum_{i=1}^N d(X_i, Y_{\pi(i)})$ of a matching $\pi \in S_N$. -/
noncomputable def matchingSumCost {N : ℕ} (X Y : Fin N → ℝ × ℝ)
    (π : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, euclidDist (X i) (Y (π i))

/-- The minimum total Euclidean matching cost $\min_{\pi \in S_N} \sum_{i=1}^N d(X_i, Y_{\pi(i)})$
between two $N$-point configurations in $\mathbb{R}^2$. -/
noncomputable def minMatchingSumCost {N : ℕ} (X Y : Fin N → ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (matchingSumCost X Y)

/-! ## Basic API -/

@[category API, AMS 52 60]
theorem euclidDist_nonneg (p q : ℝ × ℝ) : 0 ≤ euclidDist p q :=
  Real.sqrt_nonneg _

@[category API, AMS 52 60]
theorem euclidDist_self (p : ℝ × ℝ) : euclidDist p p = 0 := by
  simp [euclidDist]

@[category API, AMS 52 60]
theorem euclidDist_comm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  congr 1
  ring

@[category API, AMS 52 60]
theorem abs_fst_sub_le_euclidDist (p q : ℝ × ℝ) : |p.1 - q.1| ≤ euclidDist p q := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

@[category API, AMS 52 60]
theorem abs_snd_sub_le_euclidDist (p q : ℝ × ℝ) : |p.2 - q.2| ≤ euclidDist p q := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

@[category API, AMS 52 60]
theorem euclidDist_le_abs_add (p q : ℝ × ℝ) :
    euclidDist p q ≤ |p.1 - q.1| + |p.2 - q.2| := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (p.1 - q.1) ^ 2 = |p.1 - q.1| ^ 2 := (sq_abs _).symm
  have h2 : (p.2 - q.2) ^ 2 = |p.2 - q.2| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (p.1 - q.1), abs_nonneg (p.2 - q.2)]

@[category API, AMS 5 60 90]
theorem matchingSumCost_nonneg {N : ℕ} (X Y : Fin N → ℝ × ℝ) (π : Equiv.Perm (Fin N)) :
    0 ≤ matchingSumCost X Y π :=
  Finset.sum_nonneg fun _ _ => euclidDist_nonneg _ _

@[category API, AMS 5 60 90]
theorem minMatchingSumCost_nonneg {N : ℕ} (X Y : Fin N → ℝ × ℝ) :
    0 ≤ minMatchingSumCost X Y :=
  Finset.le_inf' _ _ fun π _ => matchingSumCost_nonneg X Y π

@[category API, AMS 5 60 90]
theorem minMatchingSumCost_self {N : ℕ} (X : Fin N → ℝ × ℝ) :
    minMatchingSumCost X X = 0 := by
  refine le_antisymm ?_ (minMatchingSumCost_nonneg X X)
  unfold minMatchingSumCost
  exact (Finset.inf'_le (f := matchingSumCost X X)
    (Finset.mem_univ (1 : Equiv.Perm (Fin N)))).trans_eq
      (by simp [matchingSumCost, euclidDist_self])

@[category API, AMS 5 60 90]
theorem minMatchingSumCost_comm {N : ℕ} (X Y : Fin N → ℝ × ℝ) :
    minMatchingSumCost X Y = minMatchingSumCost Y X := by
  have hcost : ∀ (A B : Fin N → ℝ × ℝ) (π : Equiv.Perm (Fin N)),
      matchingSumCost A B π = matchingSumCost B A π⁻¹ := by
    intro A B π
    unfold matchingSumCost
    refine Fintype.sum_equiv π _ _ fun i => ?_
    simp [euclidDist_comm]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun π _ => ?_
    rw [hcost Y X π]
    exact Finset.inf'_le (f := matchingSumCost X Y) (Finset.mem_univ π⁻¹)
  · refine Finset.le_inf' _ _ fun π _ => ?_
    rw [hcost X Y π]
    exact Finset.inf'_le (f := matchingSumCost Y X) (Finset.mem_univ π⁻¹)

@[category API, AMS 5 60 90]
theorem minMatchingSumCost_le_iff {N : ℕ} (X Y : Fin N → ℝ × ℝ) (c : ℝ) :
    minMatchingSumCost X Y ≤ c ↔ ∃ π : Equiv.Perm (Fin N), matchingSumCost X Y π ≤ c := by
  simp [minMatchingSumCost]

@[category API, AMS 5 60 90]
theorem orliczMatchingSum_self {N : ℕ} {α : ℝ} (hα : 0 < α) (L : ℝ) (x : Fin N → ℝ) :
    orliczMatchingSum α L x x 1 = N := by
  simp [orliczMatchingSum, Real.zero_rpow (ne_of_gt hα)]

@[category API, AMS 5 60 90]
theorem card_le_orliczMatchingSum {N : ℕ} {α L : ℝ} (hL : 0 < L) (x y : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) :
    (N : ℝ) ≤ orliczMatchingSum α L x y π := by
  calc
    (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
    _ ≤ orliczMatchingSum α L x y π := by
      refine Finset.sum_le_sum fun i _ => Real.one_le_exp ?_
      exact Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (abs_nonneg _) hL.le)) α

/-- The Orlicz matching event is closed, hence Borel measurable. -/
@[category API, AMS 5 60 90]
theorem measurableSet_orliczEvent (N : ℕ) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (L : ℝ) :
    MeasurableSet
      {p : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) | ∃ π : Equiv.Perm (Fin N),
        orliczMatchingSum α₁ L (fun i => (p.1 i).1) (fun i => (p.2 i).1) π ≤ 2 * N ∧
        orliczMatchingSum α₂ L (fun i => (p.1 i).2) (fun i => (p.2 i).2) π ≤ 2 * N} := by
  have hcont : ∀ (α : ℝ), 0 < α → ∀ (proj : ℝ × ℝ → ℝ), Continuous proj →
      ∀ (π : Equiv.Perm (Fin N)),
      Continuous fun p : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) =>
        orliczMatchingSum α L (fun i => proj (p.1 i)) (fun i => proj (p.2 i)) π := by
    intro α hα proj hproj π
    unfold orliczMatchingSum
    have hterm : ∀ i : Fin N,
        Continuous fun p : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) =>
          Real.exp ((Real.sqrt ((N : ℝ) / Real.log N) *
            (|proj (p.1 i) - proj (p.2 (π i))| / L)) ^ α) := by
      intro i
      refine Real.continuous_exp.comp (Continuous.rpow_const ?_ (fun _ => Or.inr hα.le))
      refine continuous_const.mul ((Continuous.abs ?_).div_const L)
      exact (hproj.comp ((continuous_apply i).comp continuous_fst)).sub
        (hproj.comp ((continuous_apply (π i)).comp continuous_snd))
    induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hterm a).add ih
  have hclosed : IsClosed
      (⋃ π : Equiv.Perm (Fin N),
        {p : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) |
          orliczMatchingSum α₁ L (fun i => (p.1 i).1) (fun i => (p.2 i).1) π ≤ 2 * N} ∩
        {p : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) |
          orliczMatchingSum α₂ L (fun i => (p.1 i).2) (fun i => (p.2 i).2) π ≤ 2 * N}) :=
    isClosed_iUnion_of_finite fun π =>
      (isClosed_le (hcont α₁ hα₁ Prod.fst continuous_fst π) continuous_const).inter
        (isClosed_le (hcont α₂ hα₂ Prod.snd continuous_snd π) continuous_const)
  convert hclosed.measurableSet using 1
  ext p
  simp

/-! ## Talagrand's Ultimate Matching Conjecture -/

/--
**Talagrand's Ultimate Matching Conjecture** (uniform-constant formulation) [Ta13, eq. (1)].

There exists a universal constant $L > 0$ such that for all $\alpha_1, \alpha_2 > 0$ with
$\frac{1}{\alpha_1} + \frac{1}{\alpha_2} = \frac{1}{2}$ and every integer $N \ge 2$, with
probability at least $1/2$ there exists a matching $\pi \in S_N$ satisfying, for both
coordinates $j = 1, 2$,
$$\sum_{i=1}^N \exp\!\left(\left(\sqrt{\frac{N}{\log N}}
  \frac{|X_i^j - Y_{\pi(i)}^j|}{L}\right)^{\alpha_j}\right) \le 2N.$$

Note that a constant $L$ independent of $(\alpha_1, \alpha_2)$ implies the $(\infty, 2)$ endpoint
with the same constant $L$ by sending $\alpha_1 \to \infty$ and $\alpha_2 \to 2^+$. The
unrefereed preprint [GGT26] claims a disproof of the $(\infty, 2)$ endpoint (which would refute
this uniform-$L$ formulation) alongside a proof of the fixed-exponent version
`talagrand_matching.variants.fixed_exponents`.
-/
@[category research open, AMS 5 60 90]
theorem talagrand_matching :
    ∃ L : ℝ, 0 < L ∧
      ∀ (α₁ α₂ : ℝ), 0 < α₁ → 0 < α₂ → 1 / α₁ + 1 / α₂ = 1 / 2 →
        ∀ (N : ℕ), 2 ≤ N →
          (1 / 2 : ℝ≥0∞) ≤ twoSampleMeasure N
            {p | ∃ π : Equiv.Perm (Fin N),
              orliczMatchingSum α₁ L (fun i => (p.1 i).1) (fun i => (p.2 i).1) π ≤ 2 * N ∧
              orliczMatchingSum α₂ L
                (fun i => (p.1 i).2) (fun i => (p.2 i).2) π ≤ 2 * N} := by
  sorry

/--
**Fixed-exponent formulation of Talagrand's Ultimate Matching Conjecture** [Ta21, Research
Problem 17.1.2].

For each fixed pair of finite critical exponents $\alpha_1, \alpha_2 > 0$ with
$\frac{1}{\alpha_1} + \frac{1}{\alpha_2} = \frac{1}{2}$, there exists a constant
$L = L(\alpha_1, \alpha_2) > 0$ (independent of $N$) such that for every $N \ge 2$, with
probability at least $1/2$ there exists a matching $\pi \in S_N$ satisfying both coordinate
Orlicz bounds.

Goldman, Grotto, and Trevisan [GGT26, Theorem 1.1] claim a proof of this formulation (with
probability tending to $1$ as $N \to \infty$) in an unrefereed preprint.
-/
@[category research open, AMS 5 60 90]
theorem talagrand_matching.variants.fixed_exponents :
    ∀ (α₁ α₂ : ℝ), 0 < α₁ → 0 < α₂ → 1 / α₁ + 1 / α₂ = 1 / 2 →
      ∃ L : ℝ, 0 < L ∧
        ∀ (N : ℕ), 2 ≤ N →
          (1 / 2 : ℝ≥0∞) ≤ twoSampleMeasure N
            {p | ∃ π : Equiv.Perm (Fin N),
              orliczMatchingSum α₁ L (fun i => (p.1 i).1) (fun i => (p.2 i).1) π ≤ 2 * N ∧
              orliczMatchingSum α₂ L
                (fun i => (p.1 i).2) (fun i => (p.2 i).2) π ≤ 2 * N} := by
  sorry

/--
**The $(\infty, 2)$ endpoint of Talagrand's matching problem** [Ta13, eq. (2)].

There exists $L > 0$ such that for every $N \ge 2$, with probability at least $1/2$ there exists
a matching $\pi \in S_N$ satisfying
$$\max_{i} |X_i^1 - Y_{\pi(i)}^1| \le L \frac{\sqrt{\log N}}{\sqrt{N}}
  \quad \text{and} \quad
  \sum_{i=1}^N \exp\!\left(\left(\sqrt{\frac{N}{\log N}}
    \frac{|X_i^2 - Y_{\pi(i)}^2|}{L}\right)^2\right) \le 2N.$$

Goldman, Grotto, and Trevisan [GGT26, Theorem 10.1] claim a disproof of this endpoint via a
Brownian local-time construction showing that the normalized optimal matching cost diverges in
probability.
-/
@[category research open, AMS 5 60 90]
theorem talagrand_matching.variants.infty_two :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ), 2 ≤ N →
        (1 / 2 : ℝ≥0∞) ≤ twoSampleMeasure N
          {p | ∃ π : Equiv.Perm (Fin N),
            (∀ i : Fin N, |(p.1 i).1 - (p.2 (π i)).1| ≤
              L * (Real.sqrt (Real.log N) / Real.sqrt N)) ∧
            orliczMatchingSum 2 L (fun i => (p.1 i).2) (fun i => (p.2 i).2) π ≤ 2 * N} := by
  sorry

/--
**The symmetric quartic case $\alpha_1 = \alpha_2 = 4$** [Ta13].

There exists $L > 0$ such that for every $N \ge 2$, with probability at least $1/2$ there exists
a matching $\pi \in S_N$ satisfying the $\psi_4$ Orlicz matching bound in both coordinates.
-/
@[category research open, AMS 5 60 90]
theorem talagrand_matching.variants.quartic :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ), 2 ≤ N →
        (1 / 2 : ℝ≥0∞) ≤ twoSampleMeasure N
          {p | ∃ π : Equiv.Perm (Fin N),
            orliczMatchingSum 4 L (fun i => (p.1 i).1) (fun i => (p.2 i).1) π ≤ 2 * N ∧
            orliczMatchingSum 4 L (fun i => (p.1 i).2) (fun i => (p.2 i).2) π ≤ 2 * N} := by
  sorry

/--
**Simultaneous Leighton–Shor and Ajtai–Komlós–Tusnády matching** [Ta13, eqs. (3)–(4)].

There exists $L > 0$ such that for every $N \ge 2$, with probability at least $1/2$ there exists
a single matching $\pi \in S_N$ simultaneously satisfying both
$$\max_{i} d(X_i, Y_{\pi(i)}) \le L \frac{(\log N)^{3/4}}{\sqrt{N}}
  \quad \text{and} \quad
  \sum_{i=1}^N d(X_i, Y_{\pi(i)}) \le L \sqrt{N \log N}.$$
-/
@[category research open, AMS 5 60 90]
theorem talagrand_matching.variants.simultaneous_akt_leighton_shor :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ), 2 ≤ N →
        (1 / 2 : ℝ≥0∞) ≤ twoSampleMeasure N
          {p | ∃ π : Equiv.Perm (Fin N),
            (∀ i : Fin N, euclidDist (p.1 i) (p.2 (π i)) ≤
              L * ((Real.log N) ^ ((3 : ℝ) / 4) / Real.sqrt N)) ∧
            matchingSumCost p.1 p.2 π ≤ L * Real.sqrt N * Real.sqrt (Real.log N)} := by
  sorry

/-! ## Classical solved matching theorems -/

/--
**Ajtai–Komlós–Tusnády theorem (high-probability upper bound)** [AKT84], [Ta13, eq. (4)].

There exists a universal constant $L > 0$ such that for every $N \ge 2$, with probability at
least $1/2$ the minimum Euclidean matching cost between two independent uniform $N$-point
samples in $[0, 1]^2$ is at most $L \sqrt{N \log N}$.
-/
@[category research solved, AMS 5 60 90]
theorem talagrand_matching.variants.akt_high_prob :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ), 2 ≤ N →
        (1 / 2 : ℝ≥0∞) ≤ twoSampleMeasure N
          {p | minMatchingSumCost p.1 p.2 ≤ L * Real.sqrt (N * Real.log N)} := by
  sorry

/--
**Ajtai–Komlós–Tusnády theorem (expectation bounds)** [AKT84].

There exist universal constants $0 < c \le C$ such that for every $N \ge 2$, the expected
minimum Euclidean matching cost between two independent uniform $N$-point samples in $[0, 1]^2$
satisfies
$$c \sqrt{N \log N} \le \mathbb{E}\!\left[\min_{\pi \in S_N}
  \sum_{i=1}^N d(X_i, Y_{\pi(i)})\right] \le C \sqrt{N \log N}.$$
-/
@[category research solved, AMS 5 60 90]
theorem talagrand_matching.variants.akt_expectation :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (N : ℕ), 2 ≤ N →
        c * Real.sqrt (N * Real.log N) ≤
          ∫ p, minMatchingSumCost p.1 p.2 ∂(twoSampleMeasure N) ∧
        ∫ p, minMatchingSumCost p.1 p.2 ∂(twoSampleMeasure N) ≤
          C * Real.sqrt (N * Real.log N) := by
  sorry

/--
**Leighton–Shor minimax matching theorem** [LS89], [Ta13, eq. (3)].

There exists a universal constant $L > 0$ such that for every $N \ge 2$, with probability at
least $1/2$ there exists a matching $\pi \in S_N$ between two independent uniform $N$-point
samples in $[0, 1]^2$ with maximum Euclidean edge length at most $L (\log N)^{3/4} / \sqrt{N}$.
-/
@[category research solved, AMS 5 60 90]
theorem talagrand_matching.variants.leighton_shor :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ), 2 ≤ N →
        (1 / 2 : ℝ≥0∞) ≤ twoSampleMeasure N
          {p | ∃ π : Equiv.Perm (Fin N),
            ∀ i : Fin N, euclidDist (p.1 i) (p.2 (π i)) ≤
              L * ((Real.log N) ^ ((3 : ℝ) / 4) / Real.sqrt N)} := by
  sorry

/-! ## Sanity checks and unit tests -/

/-- For $N = 1$, the minimum matching cost is simply the Euclidean distance between the two
points. -/
@[category test, AMS 5 60 90]
theorem minMatchingSumCost_one (X Y : Fin 1 → ℝ × ℝ) :
    minMatchingSumCost X Y = euclidDist (X 0) (Y 0) := by
  have huniq : ∀ π : Equiv.Perm (Fin 1), π = 1 := fun π => Subsingleton.elim π 1
  unfold minMatchingSumCost
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (f := matchingSumCost X Y)
      (Finset.mem_univ (1 : Equiv.Perm (Fin 1)))).trans_eq (by simp [matchingSumCost])
  · refine Finset.le_inf' _ _ fun π _ => ?_
    rw [huniq π]
    simp [matchingSumCost]

/-- For $N = 2$, the minimum matching cost is the smaller of the two possible pairings. -/
@[category test, AMS 5 60 90]
theorem minMatchingSumCost_two (X Y : Fin 2 → ℝ × ℝ) :
    minMatchingSumCost X Y =
      min (euclidDist (X 0) (Y 0) + euclidDist (X 1) (Y 1))
        (euclidDist (X 0) (Y 1) + euclidDist (X 1) (Y 0)) := by
  unfold minMatchingSumCost
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · exact (Finset.inf'_le (f := matchingSumCost X Y)
        (Finset.mem_univ (1 : Equiv.Perm (Fin 2)))).trans_eq
          (by simp [matchingSumCost, Fin.sum_univ_two])
    · exact (Finset.inf'_le (f := matchingSumCost X Y)
        (Finset.mem_univ (Equiv.swap (0 : Fin 2) 1))).trans_eq
          (by simp [matchingSumCost, Fin.sum_univ_two])
  · refine Finset.le_inf' _ _ fun π _ => ?_
    have hcases : π = 1 ∨ π = Equiv.swap (0 : Fin 2) 1 := by
      have h0 : π 0 = 0 ∨ π 0 = 1 := by omega
      have h1 : π 1 = 0 ∨ π 1 = 1 := by omega
      have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
      rcases h0 with h0 | h0
      · left
        ext i
        fin_cases i
        · simp [h0]
        · rcases h1 with h1 | h1
          · exact absurd (h0.trans h1.symm) hne
          · simp [h1]
      · right
        ext i
        fin_cases i
        · simp [h0]
        · rcases h1 with h1 | h1
          · simp [h1]
          · exact absurd (h0.trans h1.symm) hne
    rcases hcases with rfl | rfl
    · exact (min_le_left _ _).trans_eq (by simp [matchingSumCost, Fin.sum_univ_two])
    · exact (min_le_right _ _).trans_eq (by simp [matchingSumCost, Fin.sum_univ_two])

/-- As observed by Talagrand [Ta13], the $\psi_4$ Orlicz matching bound
$\sum_{i=1}^N \exp(a_i^4) \le 2N$ implies the coordinatewise bottleneck bound
$|x_i - y_{\pi(i)}| \le L (\log(2N))^{1/4} \sqrt{\log N / N}$. -/
@[category test, AMS 5 60 90]
theorem orlicz_four_implies_bottleneck {N : ℕ} (hN : 2 ≤ N) {L : ℝ} (hL : 0 < L)
    (x y : Fin N → ℝ) (π : Equiv.Perm (Fin N))
    (h : orliczMatchingSum 4 L x y π ≤ 2 * N) (i : Fin N) :
    |x i - y (π i)| ≤
      L * (Real.log (2 * N)) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N / N) := by
  set a : ℝ := Real.sqrt ((N : ℝ) / Real.log N) * (|x i - y (π i)| / L)
  have hNpos : (0 : ℝ) < N := by positivity
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have ha_nonneg : 0 ≤ a := by positivity
  have hterm : Real.exp (a ^ (4 : ℝ)) ≤ 2 * N := by
    unfold orliczMatchingSum at h
    refine le_trans ?_ h
    exact Finset.single_le_sum
      (f := fun j => Real.exp ((Real.sqrt ((N : ℝ) / Real.log N) * (|x j - y (π j)| / L)) ^
        (4 : ℝ)))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hpow : a ^ (4 : ℝ) ≤ Real.log (2 * N) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr hterm
  have ha_le : a ≤ (Real.log (2 * N)) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha_nonneg 4) hpow
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul ha_nonneg] at h1
    simpa using h1
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) / Real.log N) := Real.sqrt_pos.mpr (div_pos hNpos hlogN)
  have hinv : (Real.sqrt ((N : ℝ) / Real.log N))⁻¹ = Real.sqrt (Real.log N / N) := by
    rw [← Real.sqrt_inv, inv_div]
  have hdiv : |x i - y (π i)| / L ≤
      (Real.log (2 * N)) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N / N) := by
    calc
      |x i - y (π i)| / L = (Real.sqrt ((N : ℝ) / Real.log N))⁻¹ * a := by
        simp only [a]
        field_simp [hsqrt_pos.ne']
      _ ≤ (Real.sqrt ((N : ℝ) / Real.log N))⁻¹ * (Real.log (2 * N)) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left ha_le (inv_nonneg.mpr hsqrt_pos.le)
      _ = (Real.log (2 * N)) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N / N) := by
        rw [hinv, mul_comm]
  calc
    |x i - y (π i)| = L * (|x i - y (π i)| / L) := by field_simp [hL.ne']
    _ ≤ L * ((Real.log (2 * N)) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N / N)) :=
      mul_le_mul_of_nonneg_left hdiv hL.le
    _ = L * (Real.log (2 * N)) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N / N) := by ring

/-- Combining both coordinates, the $\psi_4$ Orlicz matching bounds yield a planar Euclidean
bottleneck bound of order $(\log N)^{3/4} / \sqrt{N}$. -/
@[category test, AMS 5 60 90]
theorem orlicz_four_implies_euclid_bottleneck {N : ℕ} (hN : 2 ≤ N) {L : ℝ} (hL : 0 < L)
    (X Y : Fin N → ℝ × ℝ) (π : Equiv.Perm (Fin N))
    (h₁ : orliczMatchingSum 4 L (fun i => (X i).1) (fun i => (Y i).1) π ≤ 2 * N)
    (h₂ : orliczMatchingSum 4 L (fun i => (X i).2) (fun i => (Y i).2) π ≤ 2 * N)
    (i : Fin N) :
    euclidDist (X i) (Y (π i)) ≤
      2 * L * (Real.log (2 * N)) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log N / N) := by
  have hb₁ := orlicz_four_implies_bottleneck hN hL (fun j => (X j).1) (fun j => (Y j).1) π h₁ i
  have hb₂ := orlicz_four_implies_bottleneck hN hL (fun j => (X j).2) (fun j => (Y j).2) π h₂ i
  have htri := euclidDist_le_abs_add (X i) (Y (π i))
  linarith

end TalagrandMatching
