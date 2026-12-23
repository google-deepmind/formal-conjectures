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
# Gromov's filling area conjecture

Gromov asked for the least area of a compact orientable Riemannian surface whose boundary is the
unit circle and whose intrinsic distance restricts to the circle distance. The conjectured minimum
is $2\pi$, the area of the unit hemisphere.

The conjecture is proved when the filling is a disk, and for orientable fillings of genus one. It
remains open for orientable surfaces of genus at least $2$.

*References:*
* M. Gromov, [*Filling Riemannian manifolds*](https://www.ihes.fr/~gromov/wp/site/wp-content/uploads/2018/08/fillingRiemannianManifolds.pdf#page=13),
  §2.2, J. Differential Geom. **18** (1983), 1–147.
* V. Bangert, C. Croke, S. Ivanov, and M. Katz,
  [*Filling area conjecture and ovalless real hyperelliptic surfaces*](https://arxiv.org/abs/math/0405583),
  Geom. Funct. Anal. **15** (2005), 577–597.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace GromovFillingAreaConjecture

/-- The Euclidean plane. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Euclidean space of dimension `N`. -/
abbrev EN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The unit circle in the plane. -/
def OnCircle (p : R2) : Prop :=
  ‖p‖ = 1

/-- Intrinsic distance on the unit circle, `arccos ⟪p, q⟫`. -/
noncomputable def circleDist (p q : R2) : ℝ :=
  Real.arccos ⟪p, q⟫

/-- The closed unit disk. -/
def unitDisk : Set R2 :=
  {p | ‖p‖ ≤ 1}

/-- The east pole of the unit circle. -/
noncomputable def east : R2 :=
  EuclideanSpace.single (0 : Fin 2) 1

/-- Variation length of a path, as the total variation on `[0, 1]`. -/
noncomputable def pathLength {N : ℕ} (γ : ℝ → EN N) : ℝ≥0∞ :=
  eVariationOn γ (Icc 0 1)

/-- A continuous path in `M` from `x` to `y`. -/
def IsPathIn {N : ℕ} (M : Set (EN N)) (γ : ℝ → EN N) (x y : EN N) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M

/-- Intrinsic distance in `M`, the infimum of lengths of continuous paths in `M`. -/
noncomputable def intrinsicDist {N : ℕ} (M : Set (EN N)) (x y : EN N) : ℝ≥0∞ :=
  ⨅ γ : {γ : ℝ → EN N // IsPathIn M γ x y}, pathLength γ.1

/-- A half-plane chart on a subset of Euclidean space. The boundary is the locus where the first
coordinate vanishes. -/
structure HalfPlaneChart (N : ℕ) (M : Set (EN N)) where
  /-- The chart domain, relatively open in `M`. -/
  source : Set (EN N)
  source_subset : source ⊆ M
  source_open : ∃ U : Set (EN N), IsOpen U ∧ source = U ∩ M
  /-- The chart image, relatively open in the closed half-plane `{u | 0 ≤ u 0}`. -/
  target : Set R2
  target_subset : target ⊆ {u : R2 | 0 ≤ u 0}
  target_open : ∃ V : Set R2, IsOpen V ∧ target = V ∩ {u : R2 | 0 ≤ u 0}
  /-- The chart map into the closed half-plane. -/
  toFun : EN N → R2
  /-- The inverse chart. -/
  invFun : R2 → EN N
  mapsTo_toFun : MapsTo toFun source target
  mapsTo_invFun : MapsTo invFun target source
  continuous_toFun : ContinuousOn toFun source
  continuous_invFun : ContinuousOn invFun target
  left_inv : ∀ x ∈ source, invFun (toFun x) = x
  right_inv : ∀ u ∈ target, toFun (invFun u) = u
  smooth_invFun : ContDiffOn ℝ (⊤ : WithTop ℕ∞) invFun target

/-- The Jacobian determinant of a planar transition map. -/
noncomputable def transitionDet (τ : R2 → R2) (u : R2) : ℝ :=
  (fderiv ℝ τ u).det

/-- A compact connected orientable smooth surface with circle boundary, isometrically filling the
unit circle. -/
structure IsometricFilling where
  /-- Ambient dimension. -/
  N : ℕ
  /-- The surface as a subset of Euclidean space. -/
  carrier : Set (EN N)
  compact : IsCompact carrier
  connected : IsConnected carrier
  /-- A finite atlas of half-plane charts. -/
  charts : List (HalfPlaneChart N carrier)
  covers : ∀ x ∈ carrier, ∃ c ∈ charts, x ∈ c.source
  /-- Transition maps are smooth on chart overlaps. -/
  smooth_transition : ∀ c ∈ charts, ∀ d ∈ charts,
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (d.toFun ∘ c.invFun) (c.target ∩ c.invFun ⁻¹' d.source)
  /-- Transition maps have positive Jacobian determinant, so the atlas is oriented. -/
  oriented : ∀ c ∈ charts, ∀ d ∈ charts, ∀ u ∈ c.target,
    c.invFun u ∈ d.source →
      0 < transitionDet (d.toFun ∘ c.invFun) u
  /-- Chart inverses are immersions on chart targets. -/
  immersion : ∀ c ∈ charts, ∀ u ∈ c.target,
    Function.Injective (fderiv ℝ c.invFun u)
  /-- The boundary inclusion of the unit circle. -/
  boundary : R2 → EN N
  boundary_mem : ∀ p, OnCircle p → boundary p ∈ carrier
  boundary_inj : ∀ p q, OnCircle p → OnCircle q → boundary p = boundary q → p = q
  /-- Boundary points are exactly the chart points with vanishing first coordinate. -/
  boundary_iff : ∀ x ∈ carrier,
    (∃ p, OnCircle p ∧ boundary p = x) ↔
      ∃ c ∈ charts, x ∈ c.source ∧ (c.toFun x) 0 = 0
  /-- The intrinsic distance on the boundary is the circle distance. -/
  isometric : ∀ p q, OnCircle p → OnCircle q →
    intrinsicDist carrier (boundary p) (boundary q) = ENNReal.ofReal (circleDist p q)

/-- The two-dimensional Euclidean Hausdorff (Riemannian) area of a filling. -/
noncomputable def fillingArea (F : IsometricFilling) : ℝ≥0∞ :=
  μHE[2] F.carrier

/--
**Gromov's filling area conjecture.**

Every compact connected orientable Riemannian surface that fills the unit circle isometrically has
area at least $2\pi$.
-/
@[category research open, AMS 53]
theorem gromov_filling_area_conjecture (F : IsometricFilling) :
    ENNReal.ofReal (2 * Real.pi) ≤ fillingArea F := by
  sorry

@[category API, AMS 53]
lemma abs_inner_le_one {p q : R2} (hp : OnCircle p) (hq : OnCircle q) : |⟪p, q⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm p q
  rw [hp, hq, mul_one] at h
  exact h

/-- The circle distance from a point to itself is zero. -/
@[category test, AMS 53]
theorem circleDist_self {p : R2} (hp : OnCircle p) : circleDist p p = 0 := by
  have hinner : ⟪p, p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [circleDist, hinner, Real.arccos_one]

/-- The circle distance is symmetric. -/
@[category test, AMS 53]
theorem circleDist_symm (p q : R2) : circleDist p q = circleDist q p := by
  simp [circleDist, real_inner_comm]

/-- The circle distance is nonnegative. -/
@[category test, AMS 53]
theorem circleDist_nonneg (p q : R2) : 0 ≤ circleDist p q :=
  Real.arccos_nonneg _

/-- The circle distance is at most `π`. -/
@[category test, AMS 53]
theorem circleDist_le_pi (p q : R2) : circleDist p q ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Antipodal points on the unit circle are distance `π` apart. -/
@[category test, AMS 53]
theorem circleDist_antipodal {p : R2} (hp : OnCircle p) : circleDist p (-p) = Real.pi := by
  have : ⟪p, -p⟫ = -1 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hp, one_pow]
  simp [circleDist, this, Real.arccos_neg_one]

@[category API, AMS 53]
lemma eVariationOn_const {N : ℕ} (x : EN N) :
    eVariationOn (fun _ : ℝ => x) (Icc (0 : ℝ) 1) = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup_le ?_
  rintro ⟨n, u, _, _⟩
  simp

@[category API, AMS 53]
lemma pathLength_const {N : ℕ} (x : EN N) : pathLength (fun _ : ℝ => x) = 0 :=
  eVariationOn_const x

/-- The intrinsic distance from a point of `M` to itself is zero. -/
@[category test, AMS 53]
theorem intrinsicDist_self {N : ℕ} {M : Set (EN N)} {x : EN N} (hx : x ∈ M) :
    intrinsicDist M x x = 0 := by
  let γ : {γ : ℝ → EN N // IsPathIn M γ x x} :=
    ⟨fun _ => x, continuousOn_const, rfl, rfl, fun _ _ => hx⟩
  refine le_antisymm ?_ bot_le
  have hle := iInf_le (fun γ : {γ : ℝ → EN N // IsPathIn M γ x x} => pathLength γ.1) γ
  have hlen : pathLength γ.1 = 0 := pathLength_const x
  simpa [intrinsicDist, hlen] using hle

@[category API, AMS 53]
lemma isPathIn_reverse {N : ℕ} {M : Set (EN N)} {γ : ℝ → EN N} {x y : EN N}
    (hγ : IsPathIn M γ x y) : IsPathIn M (fun t => γ (1 - t)) y x := by
  refine ⟨hγ.1.comp (continuous_const.sub continuous_id).continuousOn ?_, ?_, ?_, ?_⟩
  · intro t ht
    constructor <;> linarith [ht.1, ht.2]
  · simp [hγ.2.2.1]
  · simp [hγ.2.1]
  · intro t ht
    exact hγ.2.2.2 _ ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

@[category API, AMS 53]
lemma reversePartition_monotone {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u) :
    Monotone fun i => if i ≤ n then 1 - u (n - i) else 1 - u 0 := by
  intro i j hij
  by_cases hj : j ≤ n
  · have hi : i ≤ n := hij.trans hj
    have hsub : n - j ≤ n - i := Nat.sub_le_sub_left hij n
    have := hu hsub
    simp [hi, hj]
    linarith
  · have hj' : ¬ j ≤ n := hj
    simp [hj']
    by_cases hi : i ≤ n
    · have : u 0 ≤ u (n - i) := hu (Nat.zero_le _)
      simp [hi]
      linarith
    · simp [hi]

@[category API, AMS 53]
lemma reversePartition_mem {n : ℕ} {u : ℕ → ℝ} (hus : ∀ i, u i ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    (if i ≤ n then 1 - u (n - i) else 1 - u 0) ∈ Icc (0 : ℝ) 1 := by
  by_cases hi : i ≤ n
  · have hu : u (n - i) ∈ Icc (0 : ℝ) 1 := hus _
    simp [hi]
    constructor <;> linarith [hu.1, hu.2]
  · have hu0 : u 0 ∈ Icc (0 : ℝ) 1 := hus 0
    simp [hi]
    constructor <;> linarith [hu0.1, hu0.2]

@[category API, AMS 53]
lemma eVariationOn_reverse {N : ℕ} (γ : ℝ → EN N) :
    eVariationOn (fun t => γ (1 - t)) (Icc (0 : ℝ) 1) = eVariationOn γ (Icc (0 : ℝ) 1) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hus⟩
    let v : ℕ → ℝ := fun i => if i ≤ n then 1 - u (n - i) else 1 - u 0
    have hsum :
        ∑ i ∈ Finset.range n, edist (γ (1 - u (i + 1))) (γ (1 - u i)) =
          ∑ i ∈ Finset.range n, edist (γ (v (i + 1))) (γ (v i)) := by
      rw [← Finset.sum_range_reflect
        (fun i => edist (γ (v (i + 1))) (γ (v i))) n]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : i < n := Finset.mem_range.1 hi
      have hleft : n - 1 - i + 1 ≤ n := by omega
      have hright : n - 1 - i ≤ n := by omega
      have hv1 : v (n - 1 - i + 1) = 1 - u i := by
        have : n - 1 - i + 1 = n - i := by omega
        simp [v, this, show n - i ≤ n by omega, Nat.sub_sub_self (show i ≤ n by omega)]
      have hv0 : v (n - 1 - i) = 1 - u (i + 1) := by
        have : n - (n - 1 - i) = i + 1 := by omega
        simp [v, hright, this]
      simp [hv1, hv0, edist_comm]
    rw [hsum]
    exact eVariationOn.sum_le (reversePartition_monotone hu) (reversePartition_mem hus)
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hus⟩
    let v : ℕ → ℝ := fun i => if i ≤ n then 1 - u (n - i) else 1 - u 0
    have hsum :
        ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) =
          ∑ i ∈ Finset.range n,
            edist (γ (1 - v (i + 1))) (γ (1 - v i)) := by
      rw [← Finset.sum_range_reflect
        (fun i => edist (γ (1 - v (i + 1))) (γ (1 - v i))) n]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : i < n := Finset.mem_range.1 hi
      have hleft : n - 1 - i + 1 ≤ n := by omega
      have hright : n - 1 - i ≤ n := by omega
      have hv1 : v (n - 1 - i + 1) = 1 - u i := by
        have : n - 1 - i + 1 = n - i := by omega
        simp [v, this, show n - i ≤ n by omega, Nat.sub_sub_self (show i ≤ n by omega)]
      have hv0 : v (n - 1 - i) = 1 - u (i + 1) := by
        have : n - (n - 1 - i) = i + 1 := by omega
        simp [v, hright, this]
      simp [hv1, hv0, edist_comm]
    rw [hsum]
    exact eVariationOn.sum_le (f := fun t => γ (1 - t))
      (reversePartition_monotone hu) (reversePartition_mem hus)

/-- The intrinsic distance is symmetric. -/
@[category test, AMS 53]
theorem intrinsicDist_symm {N : ℕ} (M : Set (EN N)) (x y : EN N) :
    intrinsicDist M x y = intrinsicDist M y x := by
  refine le_antisymm ?_ ?_
  · refine le_iInf ?_
    intro γ
    let δ : {δ : ℝ → EN N // IsPathIn M δ x y} :=
      ⟨fun t => γ.1 (1 - t), isPathIn_reverse γ.2⟩
    have hlen : pathLength δ.1 = pathLength γ.1 := eVariationOn_reverse γ.1
    simpa [intrinsicDist, hlen] using iInf_le (fun δ => pathLength δ.1) δ
  · refine le_iInf ?_
    intro γ
    let δ : {δ : ℝ → EN N // IsPathIn M δ y x} :=
      ⟨fun t => γ.1 (1 - t), isPathIn_reverse γ.2⟩
    have hlen : pathLength δ.1 = pathLength γ.1 := eVariationOn_reverse γ.1
    simpa [intrinsicDist, hlen] using iInf_le (fun δ => pathLength δ.1) δ

/-- The intrinsic distance is at least the ambient Euclidean distance. -/
@[category test, AMS 53]
theorem edist_le_intrinsicDist {N : ℕ} {M : Set (EN N)} {x y : EN N}
    (h : ∃ γ, IsPathIn M γ x y) : edist x y ≤ intrinsicDist M x y := by
  obtain ⟨γ0, hγ0⟩ := h
  let γ0' : {γ : ℝ → EN N // IsPathIn M γ x y} := ⟨γ0, hγ0⟩
  have : Nonempty {γ : ℝ → EN N // IsPathIn M γ x y} := ⟨γ0'⟩
  refine le_iInf ?_
  intro γ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hstart : γ.1 0 = x := γ.2.2.1
  have hend : γ.1 1 = y := γ.2.2.2.1
  simpa [intrinsicDist, pathLength, hstart, hend] using
    eVariationOn.edist_le γ.1 h0 h1

@[category API, AMS 53]
lemma east_norm : ‖east‖ = 1 := by
  simp [east]

@[category API, AMS 53]
lemma east_mem_disk : east ∈ unitDisk := by
  simp [unitDisk, east_norm]

@[category API, AMS 53]
lemma neg_east_mem_disk : -east ∈ unitDisk := by
  simp [unitDisk, east_norm]

@[category API, AMS 53]
lemma dist_east_neg : dist east (-east) = 2 := by
  have : east - -east = (2 : ℝ) • east := by
    simp [two_smul]
  rw [dist_eq_norm, this, norm_smul, east_norm]
  norm_num

@[category API, AMS 53]
lemma segment_mem_disk {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    east + t • (-east - east) ∈ unitDisk := by
  have h : east + t • (-east - east) = (1 - 2 * t) • east := by
    ext i
    fin_cases i <;> simp [east]
    ring
  change ‖east + t • (-east - east)‖ ≤ 1
  rw [h, norm_smul, east_norm, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ht.1, ht.2]

@[category API, AMS 53]
lemma edist_segment (s t : ℝ) :
    edist (east + s • (-east - east)) (east + t • (-east - east)) =
      ENNReal.ofReal (|s - t| * 2) := by
  have hs : east + s • (-east - east) = (1 - 2 * s) • east := by
    ext i
    fin_cases i <;> simp [east]
    ring
  have ht : east + t • (-east - east) = (1 - 2 * t) • east := by
    ext i
    fin_cases i <;> simp [east]
    ring
  rw [hs, ht, edist_dist, dist_eq_norm]
  have hdiff : (1 - 2 * s) • east - (1 - 2 * t) • east = (2 * (t - s)) • east := by
    ext i
    fin_cases i <;> simp [east]
    ring
  rw [hdiff, norm_smul, east_norm, mul_one, Real.norm_eq_abs, abs_mul]
  simp [abs_sub_comm, mul_comm]

@[category API, AMS 53]
lemma pathLength_segment :
    pathLength (fun t : ℝ => east + t • (-east - east)) = 2 := by
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hus⟩
    have hsum :
        ∑ i ∈ Finset.range n,
            edist (east + u (i + 1) • (-east - east)) (east + u i • (-east - east)) =
          ∑ i ∈ Finset.range n, ENNReal.ofReal ((u (i + 1) - u i) * 2) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [edist_segment, abs_of_nonneg]
      exact sub_nonneg.2 (hu (Nat.le_succ _))
    rw [hsum]
    have htel :
        ∑ i ∈ Finset.range n, (u (i + 1) - u i) = u n - u 0 := by
      simpa using Finset.sum_range_sub u n
    have hle : u n - u 0 ≤ 1 := by
      have h0 := hus 0
      have hn := hus n
      linarith [h0.1, hn.2]
    calc
      ∑ i ∈ Finset.range n, ENNReal.ofReal ((u (i + 1) - u i) * 2)
          = ENNReal.ofReal (∑ i ∈ Finset.range n, (u (i + 1) - u i) * 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro i _
            exact mul_nonneg (sub_nonneg.2 (hu (Nat.le_succ _))) (by norm_num)
      _ = ENNReal.ofReal ((u n - u 0) * 2) := by
            rw [← Finset.sum_mul, htel]
      _ ≤ ENNReal.ofReal (1 * 2) := by
            gcongr
      _ = 2 := by norm_num
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have := eVariationOn.edist_le (fun t : ℝ => east + t • (-east - east)) h0 h1
    have hend : east + (1 : ℝ) • (-east - east) = -east := by
      ext i
      fin_cases i <;> simp [east]
    have hstart : east + (0 : ℝ) • (-east - east) = east := by simp
    rw [hstart, hend] at this
    have hdist : edist east (-east) = 2 := by
      rw [edist_dist, dist_east_neg]
      norm_num
    simpa [pathLength, hdist] using this

/-- In the flat unit disk, the intrinsic distance between antipodal boundary points is `2`. -/
@[category test, AMS 53]
theorem flatDisk_intrinsicDist_antipodal :
    intrinsicDist unitDisk east (-east) = 2 := by
  let γ : {γ : ℝ → R2 // IsPathIn unitDisk γ east (-east)} :=
    ⟨fun t => east + t • (-east - east),
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn,
      by simp,
      by
        ext i
        fin_cases i <;> simp [east],
      fun t ht => segment_mem_disk ht⟩
  refine le_antisymm ?_ ?_
  · have hle := iInf_le (fun γ : {γ : ℝ → R2 // IsPathIn unitDisk γ east (-east)} => pathLength γ.1) γ
    have hlen : pathLength γ.1 = 2 := pathLength_segment
    simpa [intrinsicDist, hlen] using hle
  · have hpath : ∃ γ, IsPathIn unitDisk γ east (-east) := ⟨γ.1, γ.2⟩
    have := edist_le_intrinsicDist hpath
    have hdist : edist east (-east) = 2 := by
      rw [edist_dist, dist_east_neg]
      norm_num
    simpa [hdist] using this

/-- The flat unit disk is not an isometric filling of the unit circle: antipodal boundary points
have intrinsic distance `2`, while their circle distance is `π`. -/
@[category test, AMS 53]
theorem flatDisk_not_isometric :
    intrinsicDist unitDisk east (-east) ≠ ENNReal.ofReal (circleDist east (-east)) := by
  have hcircle : circleDist east (-east) = Real.pi :=
    circleDist_antipodal (by simp [OnCircle, east_norm])
  rw [flatDisk_intrinsicDist_antipodal, hcircle]
  have hlt : (2 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [← h2]
  exact ne_of_lt ((ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hlt)

/-- The upper unit hemisphere in $\mathbb{R}^3$ is an isometric filling of the unit circle. -/
@[category test, AMS 53]
theorem exists_isometricFilling_hemisphere :
    ∃ F : IsometricFilling,
      ∃ e : EN F.N ≃ₗᵢ[ℝ] EN 3,
        e '' F.carrier = {p : EN 3 | ‖p‖ = 1 ∧ 0 ≤ p 2} := by
  sorry

end GromovFillingAreaConjecture
