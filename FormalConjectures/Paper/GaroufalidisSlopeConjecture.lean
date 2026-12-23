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
# Garoufalidis's slope conjecture

Garoufalidis conjectured that every cluster point of the normalized degree sequences of the
colored Jones polynomials of a knot is a boundary slope of that knot. The conjecture is known
for alternating knots, torus knots, and adequate knots, and remains open in general.

The degrees use the normalization $J_{\mathrm{unknot}}(n,q) = 1$. The Jones slopes are the
cluster points of $4j_K(n)/n^2$ and $4j_K^*(n)/n^2$.

*References:*
* S. Garoufalidis, *The Jones slopes of a knot*, Quantum Topol. **2** (2011), 43–69.
* D. Futer, E. Kalfagianni, and J. Purcell, *Slopes and colored Jones polynomials of adequate
  links*, Proc. Amer. Math. Soc. **139** (2011).
* E. Kalfagianni and A. T. Tran, *Knot cabling and the degree of the colored Jones polynomial*,
  2015.
-/

@[expose] public section

open Filter Topology

namespace GaroufalidisSlopeConjecture

/-- A real number is a cluster point of a sequence when it is a limit of a subsequence. -/
def IsClusterPoint (a : ℕ → ℝ) (L : ℝ) : Prop :=
  MapClusterPt L atTop a

/-- The normalized Jones slope sequence $4j(n)/n^2$. The value at $0$ is immaterial. -/
noncomputable def jonesSlopeSeq (j : ℕ → ℚ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else 4 * (j n : ℝ) / (n : ℝ) ^ 2

/-- The Jones slopes attached to a degree sequence. -/
def jonesSlopes (j : ℕ → ℚ) : Set ℝ :=
  {L | IsClusterPoint (jonesSlopeSeq j) L}

/-- Colored-Jones degree data and boundary slopes of a knot. -/
structure KnotSlopeData where
  /-- Highest degree in $q$ of the normalized $n$-colored Jones polynomial. -/
  maxDeg : ℕ → ℚ
  /-- Lowest degree in $q$ of the normalized $n$-colored Jones polynomial. -/
  minDeg : ℕ → ℚ
  /-- Boundary slopes of essential surfaces in the knot exterior. -/
  boundarySlopes : Finset ℚ
  zero_mem : (0 : ℚ) ∈ boundarySlopes

/--
**Garoufalidis's slope conjecture.**

Every cluster point of the normalized colored Jones degree sequences of a knot is a boundary
slope of that knot.
-/
@[category research open, AMS 57]
theorem garoufalidis_slope_conjecture (K : KnotSlopeData) :
    jonesSlopes K.maxDeg ⊆ {x : ℝ | ∃ q ∈ K.boundarySlopes, (q : ℝ) = x} ∧
      jonesSlopes K.minDeg ⊆ {x : ℝ | ∃ q ∈ K.boundarySlopes, (q : ℝ) = x} := by
  sorry

/-- A convergent sequence has a unique cluster point. -/
@[category test, AMS 57]
lemma clusterPoints_of_tendsto {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    {M | MapClusterPt M atTop a} = {L} := by
  ext M
  constructor
  · intro hM
    by_contra hne
    obtain ⟨U, V, hU, hV, hdisj⟩ := t2_separation_nhds hne
    have hfreq : ∃ᶠ n in atTop, a n ∈ U :=
      (mapClusterPt_iff_frequently.1 hM) U hU
    have hev : ∀ᶠ n in atTop, a n ∈ V := h hV
    obtain ⟨n, hnU, hnV⟩ := (hfreq.and_eventually hev).exists
    exact Set.disjoint_left.1 hdisj hnU hnV
  · intro hM
    rcases hM with rfl
    exact h.mapClusterPt

/-- The normalized slope sequence of a quadratic degree tends to four times the leading coefficient. -/
@[category test, AMS 57]
lemma tendsto_jonesSlopeSeq_quadratic (c b a : ℚ) :
    Tendsto (jonesSlopeSeq fun n => c * n ^ 2 + b * n + a) atTop (𝓝 (4 * (c : ℝ))) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmodel : Tendsto
      (fun n : ℕ => 4 * (c : ℝ) + 4 * (b : ℝ) * (n : ℝ)⁻¹ + 4 * (a : ℝ) * ((n : ℝ)⁻¹) ^ 2)
      atTop (𝓝 (4 * (c : ℝ))) := by
    simpa using
      ((tendsto_const_nhds (x := 4 * (c : ℝ))).add
        ((tendsto_const_nhds (x := 4 * (b : ℝ))).mul hinv)).add
        ((tendsto_const_nhds (x := 4 * (a : ℝ))).mul (hinv.pow 2))
  refine hmodel.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  simp [jonesSlopeSeq, hn0]
  field_simp

/-- The unknot degree sequence has unique Jones slope $0$. -/
@[category test, AMS 57]
theorem jonesSlopes_zero : jonesSlopes (fun _ => (0 : ℚ)) = {0} := by
  have htend : Tendsto (jonesSlopeSeq fun _ => (0 : ℚ)) atTop (𝓝 0) := by
    refine ((tendsto_jonesSlopeSeq_quadratic 0 0 0).congr' ?_).trans ?_
    · filter_upwards with n
      by_cases hn : n = 0 <;> simp [jonesSlopeSeq, hn]
    · norm_num
  simpa [jonesSlopes, IsClusterPoint] using clusterPoints_of_tendsto htend

/-- A quadratic degree sequence has a unique Jones slope, four times its leading coefficient. -/
@[category test, AMS 57]
theorem jonesSlopes_quadratic (c b a : ℚ) :
    jonesSlopes (fun n => c * n ^ 2 + b * n + a) = {4 * (c : ℝ)} := by
  simpa [jonesSlopes, IsClusterPoint] using
    clusterPoints_of_tendsto (tendsto_jonesSlopeSeq_quadratic c b a)

/-- The unknot slope data. -/
def unknotData : KnotSlopeData where
  maxDeg := fun _ => 0
  minDeg := fun _ => 0
  boundarySlopes := {0}
  zero_mem := by simp

/-- The slope conjecture holds for the unknot. -/
@[category test, AMS 57]
theorem slope_conjecture_unknot :
    jonesSlopes unknotData.maxDeg ⊆ {x : ℝ | ∃ q ∈ unknotData.boundarySlopes, (q : ℝ) = x} ∧
      jonesSlopes unknotData.minDeg ⊆
        {x : ℝ | ∃ q ∈ unknotData.boundarySlopes, (q : ℝ) = x} := by
  have h : jonesSlopes (fun _ => (0 : ℚ)) = {0} := jonesSlopes_zero
  constructor <;> intro L hL
  · have : L = 0 := by
      have := h ▸ hL
      simpa using this
    exact ⟨0, by simp [unknotData], by simp [this]⟩
  · have : L = 0 := by
      have := h ▸ hL
      simpa using this
    exact ⟨0, by simp [unknotData], by simp [this]⟩

/-- Degree data for the right-handed trefoil, with leading terms $3/2$ and $0$. -/
def trefoilData : KnotSlopeData where
  maxDeg := fun n => (3 / 2) * n ^ 2
  minDeg := fun _ => 0
  boundarySlopes := {0, 6}
  zero_mem := by simp

/-- The slope conjecture holds for the right-handed trefoil. -/
@[category test, AMS 57]
theorem slope_conjecture_trefoil :
    jonesSlopes trefoilData.maxDeg ⊆ {x : ℝ | ∃ q ∈ trefoilData.boundarySlopes, (q : ℝ) = x} ∧
      jonesSlopes trefoilData.minDeg ⊆
        {x : ℝ | ∃ q ∈ trefoilData.boundarySlopes, (q : ℝ) = x} := by
  have hmax : jonesSlopes trefoilData.maxDeg = {6} := by
    have h := jonesSlopes_quadratic (3 / 2) 0 0
    norm_num at h
    simpa [trefoilData] using h
  have hmin : jonesSlopes trefoilData.minDeg = {0} := by
    simpa [trefoilData] using jonesSlopes_zero
  constructor
  · intro L hL
    have : L = 6 := by simpa [hmax] using hL
    exact ⟨6, by simp [trefoilData], by simp [this]⟩
  · intro L hL
    have : L = 0 := by simpa [hmin] using hL
    exact ⟨0, by simp [trefoilData], by simp [this]⟩

/-- A period-two quadratic degree sequence has both leading slopes as cluster points. -/
@[category test, AMS 57]
theorem jonesSlopes_periodic_quadratic (c₁ c₂ b₁ b₂ a₁ a₂ : ℚ) :
    4 * (c₁ : ℝ) ∈ jonesSlopes (fun n =>
      if n % 2 = 0 then c₁ * n ^ 2 + b₁ * n + a₁ else c₂ * n ^ 2 + b₂ * n + a₂) ∧
    4 * (c₂ : ℝ) ∈ jonesSlopes (fun n =>
      if n % 2 = 0 then c₁ * n ^ 2 + b₁ * n + a₁ else c₂ * n ^ 2 + b₂ * n + a₂) := by
  let j : ℕ → ℚ := fun n =>
    if n % 2 = 0 then c₁ * n ^ 2 + b₁ * n + a₁ else c₂ * n ^ 2 + b₂ * n + a₂
  constructor
  · -- Cluster point along even indices.
    have hsub : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by decide)) tendsto_id
    have hseq : Tendsto ((jonesSlopeSeq j) ∘ fun m => 2 * m) atTop (𝓝 (4 * (c₁ : ℝ))) := by
      refine Metric.tendsto_atTop.2 ?_
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_jonesSlopeSeq_quadratic c₁ b₁ a₁)) ε hε
      refine ⟨max N 1, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
      have h2m : N ≤ 2 * m := le_trans (le_trans (le_max_left _ _) hm) (Nat.le_mul_of_pos_left m (by decide))
      have := hN (2 * m) h2m
      have hne : 2 * m ≠ 0 := by omega
      have hj : j (2 * m) = c₁ * (2 * m) ^ 2 + b₁ * (2 * m) + a₁ := by
        simp [j]
      simpa [jonesSlopeSeq, hne, hj, Function.comp] using this
    exact (hseq.mapClusterPt).of_comp hsub
  · have hsub : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_succ_of_le (Nat.le_mul_of_pos_left m (by norm_num))) tendsto_id
    have hseq : Tendsto ((jonesSlopeSeq j) ∘ fun m => 2 * m + 1) atTop (𝓝 (4 * (c₂ : ℝ))) := by
      refine Metric.tendsto_atTop.2 ?_
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_jonesSlopeSeq_quadratic c₂ b₂ a₂)) ε hε
      refine ⟨N, fun m hm => ?_⟩
      have hidx : N ≤ 2 * m + 1 := le_trans hm (by omega)
      have := hN (2 * m + 1) hidx
      have hne : 2 * m + 1 ≠ 0 := by omega
      have hj : j (2 * m + 1) = c₂ * (2 * m + 1) ^ 2 + b₂ * (2 * m + 1) + a₂ := by
        simp [j]
      simpa [jonesSlopeSeq, hne, hj, Function.comp] using this
    exact (hseq.mapClusterPt).of_comp hsub

end GaroufalidisSlopeConjecture
