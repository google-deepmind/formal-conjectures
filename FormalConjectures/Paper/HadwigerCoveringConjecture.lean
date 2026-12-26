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
# Hadwiger's covering conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Hadwiger_conjecture_(combinatorial_geometry))
* [Ha57] H. Hadwiger, *Ungelöste Probleme Nr. 20*, Elemente der Mathematik **12** (1957), 121.
* [Le55] F. W. Levi, *Überdeckung eines Eibereiches durch Parallelverschiebungen seines offenen
  Kerns*, Archiv der Mathematik **6** (1955), 369–370.
* [GM60] I. C. Gohberg and A. S. Markus, *A certain problem about the covering of convex sets with
  homothetic ones*, Izv. Mold. Fil. Akad. Nauk SSSR **10** (1960), 87–90.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace HadwigerCoveringConjecture

/-- The closed unit cube $[0,1]^d$ in $\mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (ℝ^d) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A convex body is a compact convex set with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (ℝ^d)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A smaller positive homothet of $K$ is a set $\lambda K + v$ with $0 < \lambda < 1$. -/
def IsSmallerPositiveHomothet {d : ℕ} (K H : Set (ℝ^d)) : Prop :=
  ∃ (lam : ℝ) (v : ℝ^d), 0 < lam ∧ lam < 1 ∧ H = (fun x => lam • x + v) '' K

/-- $K$ is covered by $m$ smaller positive homothets of itself. -/
def CoveredBySmallerHomothets {d : ℕ} (K : Set (ℝ^d)) (m : ℕ) : Prop :=
  ∃ H : Fin m → Set (ℝ^d),
    (∀ i, IsSmallerPositiveHomothet K (H i)) ∧ K ⊆ ⋃ i, H i

/-- A parallelotope is an invertible affine image of the unit cube. -/
def IsParallelotope {d : ℕ} (K : Set (ℝ^d)) : Prop :=
  ∃ (A : ℝ^d ≃L[ℝ] ℝ^d) (v : ℝ^d), K = (fun x => A x + v) '' unitCube d

/--
Hadwiger's covering conjecture: every convex body $K \subset \mathbb{R}^d$ with $d \ge 1$ can be
covered by $2^d$ smaller positive homothets of $K$, and $2^d$ such copies are necessary if and only
if $K$ is a parallelotope.

Levi proved the statement in the plane. The general case remains open.
-/
@[category research open, AMS 52]
theorem hadwiger_covering_conjecture (d : ℕ) (hd : 1 ≤ d) (K : Set (ℝ^d))
    (hK : IsConvexBody K) :
    CoveredBySmallerHomothets K (2 ^ d) ∧
      (¬ CoveredBySmallerHomothets K (2 ^ d - 1) ↔ IsParallelotope K) := by
  sorry

/-- The unit cube is convex. -/
@[category test, AMS 52]
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [Set.mem_Icc] at hxi hyi ⊢
  constructor
  · have hx0 : 0 ≤ a * x i := mul_nonneg ha hxi.1
    have hy0 : 0 ≤ b * y i := mul_nonneg hb hyi.1
    simpa [PiLp.smul_apply, PiLp.add_apply] using add_nonneg hx0 hy0
  · have hx1 : a * x i ≤ a * 1 := mul_le_mul_of_nonneg_left hxi.2 ha
    have hy1 : b * y i ≤ b * 1 := mul_le_mul_of_nonneg_left hyi.2 hb
    have : a * x i + b * y i ≤ a + b := by
      simpa using add_le_add hx1 hy1
    simpa [PiLp.smul_apply, PiLp.add_apply, hab] using this

/-- The open unit cube is a nonempty open subset of the closed unit cube. -/
@[category test, AMS 52]
theorem openUnitCube_subset_interior (d : ℕ) :
    {x : ℝ^d | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} ⊆ interior (unitCube d) := by
  refine interior_maximal ?_ ?_
  · intro x hx i
    exact Set.Ioo_subset_Icc_self (hx i)
  · have hset :
        {x : ℝ^d | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} =
          ⋂ i : Fin d, (fun x : ℝ^d => x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp
    rw [hset]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)

/-- The centre of the unit cube lies in the open unit cube. -/
@[category test, AMS 52]
theorem center_mem_openUnitCube (d : ℕ) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ => (1 / 2 : ℝ)) ∈
      {x : ℝ^d | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  intro i
  simp [Set.mem_Ioo]
  norm_num

/-- The unit cube is compact. -/
@[category test, AMS 52]
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hpre : unitCube d = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Set.Icc (0 : Fin d → ℝ) 1 := by
    ext x
    simp only [unitCube, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨fun i => (hx i).1, fun i => (hx i).2⟩,
      fun hx i => ⟨hx.1 i, hx.2 i⟩⟩
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc

/-- The unit cube is a convex body. -/
@[category test, AMS 52]
theorem unitCube_isConvexBody (d : ℕ) : IsConvexBody (unitCube d) := by
  refine ⟨convex_unitCube d, isCompact_unitCube d, ?_⟩
  exact ⟨_, openUnitCube_subset_interior d (center_mem_openUnitCube d)⟩

/-- A smaller positive homothet of a convex set is convex. -/
@[category test, AMS 52]
theorem convex_smallerPositiveHomothet {d : ℕ} {K H : Set (ℝ^d)}
    (hK : Convex ℝ K) (hH : IsSmallerPositiveHomothet K H) : Convex ℝ H := by
  obtain ⟨lam, v, -, -, rfl⟩ := hH
  intro x hx y hy a b ha hb hab
  obtain ⟨x0, hx0, rfl⟩ := hx
  obtain ⟨y0, hy0, rfl⟩ := hy
  refine ⟨a • x0 + b • y0, hK hx0 hy0 ha hb hab, ?_⟩
  ext i
  simp [PiLp.smul_apply, PiLp.add_apply]
  ring_nf
  linarith [show a * v.ofLp i + b * v.ofLp i = v.ofLp i by rw [← add_mul, hab, one_mul]]

/-- Every set admits a smaller positive homothet of ratio $1/2$. -/
@[category test, AMS 52]
theorem halfHomothet_isSmaller {d : ℕ} (K : Set (ℝ^d)) :
    IsSmallerPositiveHomothet K ((fun x : ℝ^d => (1 / 2 : ℝ) • x) '' K) :=
  ⟨1 / 2, 0, by norm_num, by norm_num, by simp⟩

/-- A covering by $m$ smaller positive homothets yields a covering by $m+1$ such copies. -/
@[category test, AMS 52]
theorem coveredBySmallerHomothets_succ {d : ℕ} {K : Set (ℝ^d)} {m : ℕ}
    (h : CoveredBySmallerHomothets K m) :
    CoveredBySmallerHomothets K (m + 1) := by
  obtain ⟨H, hH, hcover⟩ := h
  refine ⟨Fin.snoc H ((fun x : ℝ^d => (1 / 2 : ℝ) • x) '' K), ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa using halfHomothet_isSmaller K
    · intro j
      simpa using hH j
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr ⟨i.castSucc, by simpa using hi⟩

/-- The unit cube is a parallelotope. -/
@[category test, AMS 52]
theorem unitCube_isParallelotope (d : ℕ) : IsParallelotope (unitCube d) :=
  ⟨ContinuousLinearEquiv.refl ℝ (ℝ^d), 0, by simp⟩

/-- The unit interval is covered by two smaller positive homothets of itself. -/
@[category test, AMS 52]
theorem unitInterval_coveredBy_two :
    CoveredBySmallerHomothets (unitCube 1) 2 := by
  let H : Fin 2 → Set (ℝ^1) := fun i =>
    if i = 0 then
      (fun x : ℝ^1 => (2 / 3 : ℝ) • x) '' unitCube 1
    else
      (fun x : ℝ^1 => (2 / 3 : ℝ) • x + EuclideanSpace.single 0 (1 / 3 : ℝ)) '' unitCube 1
  refine ⟨H, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨2 / 3, 0, by norm_num, by norm_num, by simp [H]⟩
    · exact ⟨2 / 3, EuclideanSpace.single 0 (1 / 3 : ℝ), by norm_num, by norm_num, by simp [H]⟩
  · intro x hx
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0
    by_cases hle : x 0 ≤ (2 / 3 : ℝ)
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      refine ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => (3 / 2 : ℝ) * x 0), ?_, ?_⟩
      · intro i
        fin_cases i
        simp [Set.mem_Icc]
        constructor
        · nlinarith [hx0.1]
        · nlinarith [hle]
      · ext i
        fin_cases i
        simp
        ring
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      have hge : (2 / 3 : ℝ) < x 0 := lt_of_not_ge hle
      refine ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => (3 / 2 : ℝ) * (x 0 - 1 / 3)), ?_, ?_⟩
      · intro i
        fin_cases i
        simp [Set.mem_Icc]
        constructor
        · nlinarith [hge]
        · nlinarith [hx0.2]
      · ext i
        fin_cases i
        simp [EuclideanSpace.single]
        ring

end HadwigerCoveringConjecture
