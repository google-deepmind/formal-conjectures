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
# Mahler's conjecture on the Mahler volume

For a centrally symmetric convex body $K \subseteq \mathbb{R}^n$, its *polar body* is
$$K^\circ = \{y \in \mathbb{R}^n : \langle x, y \rangle \le 1 \text{ for all } x \in K\},$$
and its *Mahler volume* (or *volume product*) is
$$P(K) = \operatorname{vol}(K) \cdot \operatorname{vol}(K^\circ).$$
In 1939, Kurt Mahler [Ma39] conjectured that $P(K) \ge \frac{4^n}{n!}$ for every centrally
symmetric convex body $K \subseteq \mathbb{R}^n$, with equality achieved by the $n$-cube
$[-1, 1]^n$ and the cross-polytope $\{x : \sum |x_i| \le 1\}$.

The case $n = 1$ is immediate, $n = 2$ was proved by Mahler [Ma39], and $n = 3$ was proved by
Iriyeh and Shibata [IS20]. The conjecture remains open for all $n \ge 4$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Mahler_volume)
- [Ma39] K. Mahler, *Ein Übertragungsprinzip für konvexe Körper*, Časopis Pěst. Mat. Fys. 68
  (1939), 93–102.
- [IS20] H. Iriyeh and M. Shibata, *Symmetric Mahler's conjecture for the volume product in the
  three dimensional case*, Duke Math. J. 169 (2020), no. 6, 1077–1134.
  [DOI](https://doi.org/10.1215/00127094-2019-0072)
-/

@[expose] public section

namespace MahlerVolumeConjecture

open scoped RealInnerProductSpace ENNReal Pointwise
open MeasureTheory

/--
The polar body $K^\circ = \{y \in \mathbb{R}^n : \forall x \in K,\; \langle x, y \rangle \le 1\}$
of a subset $K \subseteq \mathbb{R}^n$.
-/
def polarBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ x ∈ K, ⟪x, y⟫ ≤ 1}

/--
A centrally symmetric convex body in $\mathbb{R}^n$: a compact convex set with nonempty interior
that is symmetric about the origin ($-K = K$).
-/
def IsSymmConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, -x ∈ K

/--
The Mahler volume (volume product) $P(K) = \operatorname{vol}(K) \cdot \operatorname{vol}(K^\circ)$
of a subset $K \subseteq \mathbb{R}^n$.
-/
noncomputable def mahlerVolume {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  volume K * volume (polarBody K)

/--
The polar body of any subset $K \subseteq \mathbb{R}^n$ is convex.
-/
@[category API, AMS 52]
theorem polarBody_convex {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (polarBody K) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  have h1 : ⟪x, y₁⟫ ≤ 1 := hy₁ x hx
  have h2 : ⟪x, y₂⟫ ≤ 1 := hy₂ x hx
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith

/--
The polar body of any subset $K \subseteq \mathbb{R}^n$ is closed.
-/
@[category API, AMS 52]
theorem polarBody_isClosed {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (polarBody K) := by
  have h : polarBody K = ⋂ x ∈ K, {y : EuclideanSpace ℝ (Fin n) | ⟪x, y⟫ ≤ 1} := by
    ext y
    simp [polarBody]
  rw [h]
  exact isClosed_biInter fun x _ => isClosed_le (continuous_const.inner continuous_id) continuous_const

/--
If $K$ is symmetric about the origin, then so is its polar body $K^\circ$.
-/
@[category test, AMS 52]
theorem polarBody_symm {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hsym : ∀ x ∈ K, -x ∈ K) :
    ∀ y ∈ polarBody K, -y ∈ polarBody K := by
  intro y hy x hx
  have h := hy (-x) (hsym x hx)
  simpa [inner_neg_left, inner_neg_right] using h

/--
For any $c > 0$, the polar body scales inversely: $(c K)^\circ = c^{-1} K^\circ$.
-/
@[category API, AMS 52]
theorem polarBody_smul {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 < c) :
    polarBody (c • K) = c⁻¹ • polarBody K := by
  ext y
  constructor
  · intro hy
    refine ⟨c • y, ?_, by simp [hc.ne']⟩
    intro x hx
    have h := hy (c • x) (Set.smul_mem_smul_set hx)
    simpa [inner_smul_left, inner_smul_right] using h
  · rintro ⟨z, hz, rfl⟩ x hx
    rcases hx with ⟨u, hu, rfl⟩
    have h := hz u hu
    rw [inner_smul_left, inner_smul_right]
    simpa [mul_assoc, hc.ne'] using h

/--
The Mahler volume is invariant under positive dilations: $P(c K) = P(K)$ for all $c > 0$.
-/
@[category test, AMS 52]
theorem mahlerVolume_smul {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 < c) :
    mahlerVolume (c • K) = mahlerVolume K := by
  simp only [mahlerVolume, polarBody_smul K hc, Measure.addHaar_smul]
  have hmul :
      ENNReal.ofReal |c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))| *
        ENNReal.ofReal |c⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← mul_pow, mul_inv_cancel₀ hc.ne',
      one_pow, abs_one, ENNReal.ofReal_one]
  calc
    ENNReal.ofReal |c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))| * volume K *
        (ENNReal.ofReal |c⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))| *
          volume (polarBody K))
      = (ENNReal.ofReal |c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))| *
          ENNReal.ofReal |c⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))|) *
          (volume K * volume (polarBody K)) := by ring
    _ = volume K * volume (polarBody K) := by rw [hmul, one_mul]

/--
The polar body of the Euclidean closed ball of radius $r > 0$ centered at the origin is the
closed ball of radius $r^{-1}$.
-/
@[category test, AMS 52]
theorem polarBody_closedBall {n : ℕ} {r : ℝ} (hr : 0 < r) :
    polarBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r⁻¹ := by
  ext y
  simp only [polarBody, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · simp [hy0, hr.le]
    · have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hmem : ‖(r / ‖y‖) • y‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hnorm_pos.le),
          div_mul_cancel₀ _ hnorm_pos.ne']
      have h := hy ((r / ‖y‖) • y) hmem
      rw [inner_smul_left, real_inner_self_eq_norm_sq] at h
      have h' : r * ‖y‖ ≤ 1 := by
        have hsq : (r / ‖y‖) * ‖y‖ ^ 2 = r * ‖y‖ := by field_simp [hnorm_pos.ne']
        simpa [hsq] using h
      have hle : ‖y‖ ≤ 1 / r := (le_div_iff₀ hr).mpr (by linarith)
      simpa [one_div] using hle
  · intro hy x hx
    calc
      ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ r * r⁻¹ := mul_le_mul hx hy (norm_nonneg y) hr.le
      _ = 1 := mul_inv_cancel₀ hr.ne'

/--
**Mahler's conjecture** [Ma39].
For every dimension $n \ge 1$ and every centrally symmetric convex body $K \subseteq \mathbb{R}^n$,
the Mahler volume satisfies
$$\operatorname{vol}(K) \cdot \operatorname{vol}(K^\circ) \ge \frac{4^n}{n!}.$$
Proved for $n = 1, 2$ [Ma39] and $n = 3$ [IS20]; open for all $n \ge 4$.
-/
@[category research open, AMS 52]
theorem mahler_volume_conjecture {n : ℕ} (hn : 1 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsSymmConvexBody K) :
    ((4 : ℝ≥0∞) ^ n) / (n.factorial : ℝ≥0∞) ≤ mahlerVolume K := by
  sorry

end MahlerVolumeConjecture
