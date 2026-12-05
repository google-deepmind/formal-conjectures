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

public import FormalConjecturesForMathlib.Combinatorics.Additive.VCDim
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Additive VCₙ dimension of convex sets in ℝⁿ⁺¹

This file proves that every convex set in $\mathbb{R}^{n+1}$ has additive $\mathrm{VC}_n$
dimension at most $2$ for every $n \ge 2$, and at most $3$ for $n = 1$ (hence at most $3$ for
every $n \ge 1$).

The proof for $n \ge 2$ proceeds in four elementary steps:
1. **Openness and generic perturbation:** Shattering a finite $n$-dimensional $3 \times \dots \times 3$
   grid by translates of a convex set is an open condition, so we may perturb the grid vectors and
   the translation vectors into general position where every $(n + 1) \times (n + 1)$ minor of
   every apex-shifted difference matrix is non-zero and no translation difference lies in the span
   of $n$ grid edges.
2. **$3^{n-2}$ odd-parity chamber count:** In the $(n - 1)$-dimensional kernel $W$ of the
   grid-sum map, each of the $3^{n-2}$ choices of $(n - 2)$ coordinate zeros on the first $n - 2$
   factors determines a unique line whose non-zero vectors force opposite sign types on the last
   two factors (by strict extremality of all $3^n$ grid sums). This yields a bijection showing
   that the sum of door-ray counts over all apexes $a \in \{0, 1, 2\}^n$ equals $3^{n-2}$ (odd),
   so some apex $a^*$ has an odd number of door rays.
3. **Bipartite parity handshaking:** For the two subsets $S_+$ (missing the $2$ points varying
   only on coordinate $n - 1$ from $a^*$) and $S_-$ (missing the $2^{n-1}$ points differing from
   $a^*$ on all coordinates $< n - 1$), the incidence count between vertices and door $(n - 2)$-faces
   of the feasible polyhedron $P(y(S_-) - y(S_+))$ is odd, forcing a vertex whose zero set either
   hits coordinate $n - 1$ or hits all $n - 1$ coordinates $< n - 1$.
4. **Primal convex combination:** In either case, the vertex yields an explicit non-negative
   linear representation of $y(S_-) - y(S_+)$ that places an excluded grid point inside the convex
   hull of included grid points, contradicting convexity.

The base case $n = 1$ ($\mathbb{R}^2$) follows from Radon's theorem on $4$ points in $\mathbb{R}^2$
and a two-subset complementary convex-combination dichotomy.
-/

namespace VCDimConvexLib

/- ### Section 1: Transport and convex shattering openness -/

/-- Additive $\mathrm{VC}_n$ dimension is preserved under additive group isomorphisms. -/
lemma hasAddVCNDimAtMost_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {C : Set G} {n d : ℕ} (e : G ≃+ H) (h : HasAddVCNDimAtMost (e '' C) n d) :
    HasAddVCNDimAtMost C n d := by
  intro x y hxy
  apply h (fun k a => e (x k a)) (fun s => e (y s))
  intro i s
  have hsum : e (y s) + ∑ k, e (x k (i k)) = e (y s + ∑ k, x k (i k)) := by
    rw [map_add, map_sum]
  rw [hsum, Set.mem_image]
  constructor
  · rintro ⟨z, hz, hez⟩
    rw [e.injective hez] at hz
    exact (hxy i s).mp hz
  · intro hi
    exact ⟨y s + ∑ k, x k (i k), (hxy i s).mpr hi, rfl⟩

/-- Grid sum of `x : Fin n → Fin (d + 1) → E` at multi-index `i`. -/
def gridPt {n d : ℕ} {E : Type*} [AddCommMonoid E]
    (x : Fin n → Fin (d + 1) → E) (i : Fin n → Fin (d + 1)) : E :=
  ∑ k : Fin n, x k (i k)

/-- Strict separation of every excluded point from the convex hull of all included points. -/
lemma exists_strict_separator_of_shatters {n d : ℕ}
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C)
    {x : Fin n → Fin (d + 1) → (Fin (n + 1) → ℝ)}
    {y : Set (Fin n → Fin (d + 1)) → (Fin (n + 1) → ℝ)}
    (hxy : ∀ i s, y s + gridPt x i ∈ C ↔ i ∈ s) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (x' : Fin n → Fin (d + 1) → (Fin (n + 1) → ℝ))
        (y' : Set (Fin n → Fin (d + 1)) → (Fin (n + 1) → ℝ)),
        (∀ k a r, |x' k a r - x k a r| < ε) →
        (∀ s r, |y' s r - y s r| < ε) →
        ∃ C' : Set (Fin (n + 1) → ℝ), Convex ℝ C' ∧
          ∀ i s, y' s + gridPt x' i ∈ C' ↔ i ∈ s := by
  classical
  let P : Set (Fin (n + 1) → ℝ) :=
    {p | ∃ (s : Set (Fin n → Fin (d + 1))) (i : Fin n → Fin (d + 1)),
      i ∈ s ∧ p = y s + gridPt x i}
  have hP_fin : P.Finite := by
    have hsub : P ⊆ (fun q : Set (Fin n → Fin (d + 1)) × (Fin n → Fin (d + 1)) =>
        y q.1 + gridPt x q.2) '' Set.univ := by
      rintro p ⟨s, i, _, rfl⟩
      exact ⟨(s, i), trivial, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  have hP_sub : P ⊆ C := by
    rintro p ⟨s, i, hi, rfl⟩
    exact (hxy i s).mpr hi
  let K : Set (Fin (n + 1) → ℝ) := convexHull ℝ P
  have hK_conv : Convex ℝ K := convex_convexHull ℝ P
  have hK_closed : IsClosed K := (hP_fin.isCompact_convexHull ℝ).isClosed
  have hK_sub : K ⊆ C := convexHull_min hP_sub hC
  let Out : Finset (Set (Fin n → Fin (d + 1)) × (Fin n → Fin (d + 1))) :=
    Finset.univ.filter (fun q => q.2 ∉ q.1)
  have hsep : ∀ q ∈ Out, ∃ (f : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (u : ℝ),
      (∀ p ∈ K, f p < u) ∧ u < f (y q.1 + gridPt x q.2) := by
    intro q hq
    have hnot : q.2 ∉ q.1 := (Finset.mem_filter.mp hq).2
    have hnotK : y q.1 + gridPt x q.2 ∉ K := fun hmem =>
      hnot ((hxy q.2 q.1).mp (hK_sub hmem))
    exact geometric_hahn_banach_closed_point hK_conv hK_closed hnotK
  choose f u hfu using hsep
  -- Bound the operator-like L1 norm of each functional f q
  let M : Set (Fin n → Fin (d + 1)) × (Fin n → Fin (d + 1)) → ℝ := fun q =>
    if hq : q ∈ Out then ∑ r : Fin (n + 1), |f q hq (Pi.single r 1)| else 0
  have hf_bound : ∀ (q : _) (hq : q ∈ Out) (v : Fin (n + 1) → ℝ) (δ : ℝ),
      0 ≤ δ → (∀ r, |v r| ≤ δ) → |f q hq v| ≤ M q * δ := by
    intro q hq v δ hδ hv
    have hv_eq : v = ∑ r : Fin (n + 1), v r • (Pi.single r (1 : ℝ) : Fin (n + 1) → ℝ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq, map_sum]
    calc |∑ r : Fin (n + 1), f q hq (v r • Pi.single r 1)|
        ≤ ∑ r : Fin (n + 1), |f q hq (v r • Pi.single r 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin (n + 1), |v r| * |f q hq (Pi.single r 1)| := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul]
      _ ≤ ∑ r : Fin (n + 1), δ * |f q hq (Pi.single r 1)| := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact mul_le_mul_of_nonneg_right (hv r) (abs_nonneg _)
      _ = (∑ r : Fin (n + 1), |f q hq (Pi.single r 1)|) * δ := by
          rw [← Finset.mul_sum, mul_comm]
      _ = M q * δ := by simp [M, hq]
  -- Pick a single ε > 0 working for every q ∈ Out and every included point (s', i')
  let InSet : Finset (Set (Fin n → Fin (d + 1)) × (Fin n → Fin (d + 1))) :=
    Finset.univ.filter (fun q => q.2 ∈ q.1)
  have hmargin : ∀ (q : _) (hq : q ∈ Out), ∃ εq : ℝ, 0 < εq ∧
      (∀ p ∈ InSet, f q hq (y p.1 + gridPt x p.2) + (M q + 1) * ((n + 1 : ℝ) * εq) < u q hq) ∧
      u q hq + (M q + 1) * ((n + 1 : ℝ) * εq) < f q hq (y q.1 + gridPt x q.2) := by
    intro q hq
    have hMnn : 0 ≤ M q := by
      simp only [M, hq, dite_true]
      exact Finset.sum_nonneg fun r _ => abs_nonneg _
    have hdenom_pos : 0 < (M q + 1) * (n + 1 : ℝ) := by positivity
    -- Minimum gap over InSet ∪ {q}
    let gapOut : ℝ := f q hq (y q.1 + gridPt x q.2) - u q hq
    have hgapOut_pos : 0 < gapOut := sub_pos.mpr (hfu q hq).2
    let gaps : Finset ℝ := insert gapOut (InSet.image (fun p => u q hq - f q hq (y p.1 + gridPt x p.2)))
    have hgaps_ne : gaps.Nonempty := Finset.insert_nonempty _ _
    let g : ℝ := gaps.min' hgaps_ne
    have hg_pos : 0 < g := by
      rw [Finset.lt_min'_iff]
      intro val hval
      rcases Finset.mem_insert.mp hval with rfl | hmem
      · exact hgapOut_pos
      · rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
        have hpK : y p.1 + gridPt x p.2 ∈ K :=
          subset_convexHull ℝ P ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩
        exact sub_pos.mpr ((hfu q hq).1 _ hpK)
    refine ⟨g / (2 * ((M q + 1) * (n + 1 : ℝ))), by positivity, ?_, ?_⟩
    · intro p hp
      have hle : g ≤ u q hq - f q hq (y p.1 + gridPt x p.2) :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
      have hprod : (M q + 1) * ((n + 1 : ℝ) * (g / (2 * ((M q + 1) * (n + 1 : ℝ))))) = g / 2 := by
        field_simp [hdenom_pos.ne']
      linarith
    · have hle : g ≤ gapOut := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      have hprod : (M q + 1) * ((n + 1 : ℝ) * (g / (2 * ((M q + 1) * (n + 1 : ℝ))))) = g / 2 := by
        field_simp [hdenom_pos.ne']
      linarith
  choose εq hεq_pos hεq_in hεq_out using hmargin
  let epsSet : Finset ℝ := insert 1 (Out.attach.image (fun q => εq q.1 q.2))
  have heps_ne : epsSet.Nonempty := Finset.insert_nonempty _ _
  let ε : ℝ := epsSet.min' heps_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro val hval
    rcases Finset.mem_insert.mp hval with rfl | hmem
    · norm_num
    · rcases Finset.mem_image.mp hmem with ⟨q, _, rfl⟩
      exact hεq_pos q.1 q.2
  refine ⟨ε, hε_pos, ?_⟩
  intro x' y' hx' hy'
  let P' : Set (Fin (n + 1) → ℝ) :=
    {p | ∃ (s : Set (Fin n → Fin (d + 1))) (i : Fin n → Fin (d + 1)),
      i ∈ s ∧ p = y' s + gridPt x' i}
  refine ⟨convexHull ℝ P', convex_convexHull ℝ P', ?_⟩
  intro i s
  constructor
  · intro hmem
    by_contra hi
    have hq : (s, i) ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hε_le : ε ≤ εq (s, i) hq :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨(s, i), hq⟩, Finset.mem_attach _ _, rfl⟩))
    have hdiff_bound : ∀ (s₁ : Set (Fin n → Fin (d + 1))) (i₁ : Fin n → Fin (d + 1)),
        |f (s, i) hq ((y' s₁ + gridPt x' i₁) - (y s₁ + gridPt x i₁))| ≤
          (M (s, i) + 1) * ((n + 1 : ℝ) * εq (s, i) hq) := by
      intro s₁ i₁
      have hcoord : ∀ r : Fin (n + 1),
          |((y' s₁ + gridPt x' i₁) - (y s₁ + gridPt x i₁)) r| ≤ (n + 1 : ℝ) * ε := by
        intro r
        have hrew : ((y' s₁ + gridPt x' i₁) - (y s₁ + gridPt x i₁)) r =
            (y' s₁ r - y s₁ r) + ∑ k : Fin n, (x' k (i₁ k) r - x k (i₁ k) r) := by
          simp [gridPt, Finset.sum_apply, Finset.sum_sub_distrib]
          ring
        rw [hrew]
        calc |(y' s₁ r - y s₁ r) + ∑ k : Fin n, (x' k (i₁ k) r - x k (i₁ k) r)|
            ≤ |y' s₁ r - y s₁ r| + |∑ k : Fin n, (x' k (i₁ k) r - x k (i₁ k) r)| := abs_add_le _ _
          _ ≤ |y' s₁ r - y s₁ r| + ∑ k : Fin n, |x' k (i₁ k) r - x k (i₁ k) r| :=
              add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ε + ∑ _k : Fin n, ε :=
              add_le_add (le_of_lt (hy' s₁ r))
                (Finset.sum_le_sum fun k _ => le_of_lt (hx' k (i₁ k) r))
          _ = (n + 1 : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hb := hf_bound (s, i) hq _ ((n + 1 : ℝ) * ε) (by positivity) hcoord
      have hMnn : 0 ≤ M (s, i) := by
        simp only [M, hq, dite_true]
        exact Finset.sum_nonneg fun r _ => abs_nonneg _
      have hstep : M (s, i) * ((n + 1 : ℝ) * ε) ≤ (M (s, i) + 1) * ((n + 1 : ℝ) * εq (s, i) hq) := by
        have h1 : M (s, i) * ((n + 1 : ℝ) * ε) ≤ (M (s, i) + 1) * ((n + 1 : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : (M (s, i) + 1) * ((n + 1 : ℝ) * ε) ≤
            (M (s, i) + 1) * ((n + 1 : ℝ) * εq (s, i) hq) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hε_le (by positivity)) (by linarith)
        exact h1.trans h2
      exact hb.trans hstep
    -- Every point of P' has f (s, i) hq p < u (s, i) hq
    have hP'_lt : P' ⊆ {p | f (s, i) hq p < u (s, i) hq} := by
      rintro p ⟨s₁, i₁, hi₁, rfl⟩
      have hpIn : (s₁, i₁) ∈ InSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
      have hb := hdiff_bound s₁ i₁
      have hlin : f (s, i) hq (y' s₁ + gridPt x' i₁) - f (s, i) hq (y s₁ + gridPt x i₁) =
          f (s, i) hq ((y' s₁ + gridPt x' i₁) - (y s₁ + gridPt x i₁)) := by
        rw [map_sub]
      have hle := (abs_le.mp hb).2
      have hin := hεq_in (s, i) hq (s₁, i₁) hpIn
      change f (s, i) hq (y' s₁ + gridPt x' i₁) < u (s, i) hq
      linarith
    have hconv_lt : Convex ℝ {p | f (s, i) hq p < u (s, i) hq} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      change f (s, i) hq (a • p₁ + b • p₂) < u (s, i) hq
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : a * f (s, i) hq p₁ + b * f (s, i) hq p₂ < a * u (s, i) hq + b * u (s, i) hq := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hp₂
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁ ha')
            (mul_le_mul_of_nonneg_left (le_of_lt hp₂) hb)
      have h2 : a * u (s, i) hq + b * u (s, i) hq = u (s, i) hq := by
        calc a * u (s, i) hq + b * u (s, i) hq = (a + b) * u (s, i) hq := (add_mul _ _ _).symm
          _ = u (s, i) hq := by rw [hab, one_mul]
      linarith
    have hlt_u : f (s, i) hq (y' s + gridPt x' i) < u (s, i) hq :=
      convexHull_min hP'_lt hconv_lt hmem
    -- On the other hand, y' s + gridPt x' i has f > u
    have hb := hdiff_bound s i
    have hlin : f (s, i) hq (y' s + gridPt x' i) - f (s, i) hq (y s + gridPt x i) =
        f (s, i) hq ((y' s + gridPt x' i) - (y s + gridPt x i)) := by
      rw [map_sub]
    have hge := (abs_le.mp hb).1
    have hout := hεq_out (s, i) hq
    linarith
  · intro hi
    exact subset_convexHull ℝ P' ⟨s, i, hi, rfl⟩

/-- Every grid point in a shattered grid has a strictly supporting linear functional. -/
lemma exists_strict_normal_of_shatters {n d : ℕ}
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C)
    {x : Fin n → Fin (d + 1) → (Fin (n + 1) → ℝ)}
    {y : Set (Fin n → Fin (d + 1)) → (Fin (n + 1) → ℝ)}
    (hxy : ∀ i s, y s + gridPt x i ∈ C ↔ i ∈ s)
    (j : Fin n → Fin (d + 1)) :
    ∃ w : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ,
      ∀ (k : Fin n) (b : Fin (d + 1)), b ≠ j k → w (x k b - x k (j k)) < 0 := by
  classical
  let s : Set (Fin n → Fin (d + 1)) := {i | i ≠ j}
  let P : Set (Fin (n + 1) → ℝ) := (fun i => y s + gridPt x i) '' s
  have hP_fin : P.Finite := Set.toFinite P
  have hP_sub : P ⊆ C := by
    rintro _ ⟨i, hi, rfl⟩
    exact (hxy i s).mpr hi
  have hnot : y s + gridPt x j ∉ convexHull ℝ P := fun hmem => by
    have hj : j ∈ s := (hxy j s).mp (convexHull_min hP_sub hC hmem)
    exact hj rfl
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ P) (hP_fin.isCompact_convexHull ℝ).isClosed hnot
  refine ⟨f.toLinearMap, fun k b hb => ?_⟩
  let i : Fin n → Fin (d + 1) := Function.update j k b
  have hi_ne : i ≠ j := fun heq => hb (by simpa [i] using congrFun heq k)
  have hi_mem : y s + gridPt x i ∈ convexHull ℝ P :=
    subset_convexHull ℝ P ⟨i, hi_ne, rfl⟩
  have hlti : f (y s + gridPt x i) < f (y s + gridPt x j) := (hlt _ hi_mem).trans hgt
  have hdiff : (y s + gridPt x i) - (y s + gridPt x j) = x k b - x k (j k) := by
    ext r
    have hsum : gridPt x i r - gridPt x j r = x k b r - x k (j k) r := by
      simp only [gridPt, Finset.sum_apply, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k]
      · simp [i]
      · intro k' _ hk'
        simp [i, Function.update_of_ne hk']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  change f (x k b - x k (j k)) < 0
  rw [← hdiff, map_sub]
  linarith

/- ### Section 2: 1-variable line-segment generic perturbation -/

/-- Avoiding a finite family of non-zero polynomial-along-lines functions inside an open box. -/
lemma exists_in_ball_forall_ne_zero {M : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → (Fin M → ℝ) → ℝ)
    (hcont : ∀ m, Continuous (F m))
    (hwit : ∀ m, ∃ w, F m w ≠ 0)
    (hpoly : ∀ m (z w : Fin M → ℝ), ∃ p : Polynomial ℝ,
      ∀ t : ℝ, p.eval t = F m ((1 - t) • z + t • w))
    (z₀ : Fin M → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Fin M → ℝ, (∀ r, |z r - z₀ r| < ε) ∧ (∀ m, F m z ≠ 0) := by
  classical
  suffices h : ∀ (S : Finset ι), ∃ (z : Fin M → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ r, |z r - z₀ r| + δ ≤ ε) ∧
      (∀ m ∈ S, ∀ z', (∀ r, |z' r - z r| < δ) → F m z' ≠ 0) by
    obtain ⟨z, δ, hδ, hbox, hnz⟩ := h Finset.univ
    refine ⟨z, fun r => by linarith [hbox r], fun m => hnz m (Finset.mem_univ m) z (fun r => by simpa using hδ)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨z₀, ε, hε, fun r => by simp, fun m hm => (Finset.notMem_empty m hm).elim⟩
  | @insert m₀ S' hm₀ ih =>
    obtain ⟨z, δ, hδ, hbox, hnz⟩ := ih
    obtain ⟨w, hw⟩ := hwit m₀
    obtain ⟨p, hp⟩ := hpoly m₀ z w
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 := hp 1
      simp [h0] at h1
      exact hw h1.symm
    -- Bound |w r - z r|
    let R : ℝ := 1 + ∑ r : Fin M, |w r - z r|
    have hR_pos : 0 < R := by
      have : 0 ≤ ∑ r : Fin M, |w r - z r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hdiff_le : ∀ r, |w r - z r| ≤ R := fun r => by
      have hle : |w r - z r| ≤ ∑ r' : Fin M, |w r' - z r'| :=
        Finset.single_le_sum (f := fun r' => |w r' - z r'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
      linarith
    -- Pick t* ∈ (0, δ / (2 * R)) which is not a root of p
    let η : ℝ := δ / (2 * R)
    have hη_pos : 0 < η := by positivity
    have hinf : (Set.Ioo (0 : ℝ) η).Infinite := Set.Ioo_infinite hη_pos
    have hfin_roots : ({t : ℝ | p.eval t = 0}).Finite := by
      have hsub : {t : ℝ | p.eval t = 0} ⊆ (p.roots.toFinset : Set ℝ) := by
        intro t ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hp_ne).mpr ht))
      exact (Finset.finite_toSet _).subset hsub
    obtain ⟨t, ht_Ioo, ht_nroot⟩ := (hinf.sdiff hfin_roots).nonempty
    have ht_pos : 0 < t := ht_Ioo.1
    have ht_lt : t < η := ht_Ioo.2
    let z' : Fin M → ℝ := (1 - t) • z + t • w
    have hz'_close : ∀ r, |z' r - z r| < δ / 2 := by
      intro r
      have heq : z' r - z r = t * (w r - z r) := by
        simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, abs_mul, abs_of_pos ht_pos]
      calc t * |w r - z r| ≤ t * R := mul_le_mul_of_nonneg_left (hdiff_le r) (le_of_lt ht_pos)
        _ < η * R := mul_lt_mul_of_pos_right ht_lt hR_pos
        _ = δ / 2 := by dsimp [η]; field_simp [hR_pos.ne']
    have hFm₀_ne : F m₀ z' ≠ 0 := by
      rw [← hp t]
      exact ht_nroot
    -- By continuity of F m₀ at z', find δ₁ > 0 on which F m₀ ≠ 0
    have hopen : IsOpen {u : Fin M → ℝ | F m₀ u ≠ 0} :=
      isOpen_ne.preimage (hcont m₀)
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.isOpen_iff.mp hopen z' hFm₀_ne
    let δ' : ℝ := min (δ / 2) δ₁
    have hδ'_pos : 0 < δ' := lt_min (by positivity) hδ₁_pos
    refine ⟨z', δ', hδ'_pos, ?_, ?_⟩
    · intro r
      have h1 : |z' r - z₀ r| ≤ |z' r - z r| + |z r - z₀ r| := by
        have := abs_add_le (z' r - z r) (z r - z₀ r)
        simpa [sub_add_sub_cancel] using this
      have h2 := hz'_close r
      have h3 : δ' ≤ δ / 2 := min_le_left _ _
      linarith [hbox r]
    · intro m hm u hu
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₁_pos]
        intro r
        rw [Real.dist_eq]
        exact (hu r).trans_le (min_le_right _ _)
      · apply hnz m hm' u
        intro r
        have h1 : |u r - z r| ≤ |u r - z' r| + |z' r - z r| := by
          have := abs_add_le (u r - z' r) (z' r - z r)
          simpa [sub_add_sub_cancel] using this
        have h2 := hz'_close r
        have h3 : δ' ≤ δ / 2 := min_le_left _ _
        linarith [hu r]

/-- Index type for the `2n` non-apex columns associated with an apex `a : Fin n → Fin 3`. -/
abbrev NonApexIdx (n : ℕ) (a : Fin n → Fin 3) := {p : Fin n × Fin 3 // p.2 ≠ a p.1}

/-- The `(n + 1) × (n + 1)` matrix formed by selecting `n + 1` columns from the apex-shifted
differences `x k b - x k (a k)`. -/
def subDiffMatrix {n : ℕ} (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ))
    (a : Fin n → Fin 3) (cols : Fin (n + 1) → NonApexIdx n a) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun r j => x (cols j).1.1 (cols j).1.2 r - x (cols j).1.1 (a (cols j).1.1) r

/-- Generic position condition on `x`: every injective selection of `n + 1` apex-shifted columns
has non-zero determinant. -/
def IsGenericGrid {n : ℕ} (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)) : Prop :=
  ∀ (a : Fin n → Fin 3) (cols : Fin (n + 1) → NonApexIdx n a),
    Function.Injective cols → (subDiffMatrix x a cols).det ≠ 0

/-- Flatten `Fin n → Fin 3 → (Fin (n + 1) → ℝ)` to `Fin (n * 3 * (n + 1)) → ℝ`. -/
def gridEquiv (n : ℕ) : (Fin n × Fin 3 × Fin (n + 1)) ≃ Fin (n * 3 * (n + 1)) :=
  (Equiv.prodAssoc (Fin n) (Fin 3) (Fin (n + 1))).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

/-- Every grid `x` can be arbitrarily slightly perturbed to a generic grid `x'`. -/
lemma exists_generic_grid_close {n : ℕ}
    (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' : Fin n → Fin 3 → (Fin (n + 1) → ℝ),
      (∀ k b r, |x' k b r - x k b r| < ε) ∧ IsGenericGrid x' := by
  classical
  let e := gridEquiv n
  let toX : (Fin (n * 3 * (n + 1)) → ℝ) → (Fin n → Fin 3 → (Fin (n + 1) → ℝ)) :=
    fun z k b r => z (e (k, b, r))
  let fromX : (Fin n → Fin 3 → (Fin (n + 1) → ℝ)) → (Fin (n * 3 * (n + 1)) → ℝ) :=
    fun x0 idx => let t := e.symm idx; x0 t.1 t.2.1 t.2.2
  let ι := Σ a : Fin n → Fin 3, {cols : Fin (n + 1) → NonApexIdx n a // Function.Injective cols}
  let F : ι → (Fin (n * 3 * (n + 1)) → ℝ) → ℝ :=
    fun m z => (subDiffMatrix (toX z) m.1 m.2.1).det
  have hcont : ∀ m : ι, Continuous (F m) := by
    intro m
    apply Continuous.matrix_det
    refine continuous_pi fun r => continuous_pi fun j => ?_
    exact (continuous_apply _).sub (continuous_apply _)
  have hwit : ∀ m : ι, ∃ w, F m w ≠ 0 := by
    intro ⟨a, ⟨cols, hinj⟩⟩
    let wX : Fin n → Fin 3 → (Fin (n + 1) → ℝ) := fun k b r =>
      if hb : b = a k then 0
      else if h : ∃ j : Fin (n + 1), cols j = ⟨(k, b), hb⟩ then
        if r = Classical.choose h then 1 else 0
      else 0
    refine ⟨fromX wX, ?_⟩
    have hto : toX (fromX wX) = wX := by
      ext k b r
      simp [toX, fromX]
    have hmat : subDiffMatrix (toX (fromX wX)) a cols = 1 := by
      rw [hto]
      ext r j
      simp only [subDiffMatrix, wX, Matrix.one_apply]
      have hne : (cols j).1.2 ≠ a (cols j).1.1 := (cols j).2
      have hex : ∃ j' : Fin (n + 1), cols j' = ⟨((cols j).1.1, (cols j).1.2), hne⟩ :=
        ⟨j, Subtype.ext rfl⟩
      have hch : Classical.choose hex = j := hinj (Classical.choose_spec hex)
      simp [hne, hex, hch]
    change (subDiffMatrix (toX (fromX wX)) a cols).det ≠ 0
    rw [hmat, Matrix.det_one]
    norm_num
  have hpoly : ∀ (m : ι) (z w : Fin (n * 3 * (n + 1)) → ℝ),
      ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = F m ((1 - t) • z + t • w) := by
    intro ⟨a, ⟨cols, _⟩⟩ z w
    let Mpoly : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial ℝ) := fun r j =>
      let i1 := e ((cols j).1.1, (cols j).1.2, r)
      let i0 := e ((cols j).1.1, a (cols j).1.1, r)
      Polynomial.C (z i1 - z i0) + Polynomial.X * Polynomial.C ((w i1 - w i0) - (z i1 - z i0))
    refine ⟨Mpoly.det, fun t => ?_⟩
    have heval : (Polynomial.evalRingHom t) Mpoly.det =
        (Mpoly.map (Polynomial.evalRingHom t)).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change (Polynomial.evalRingHom t) Mpoly.det = (subDiffMatrix (toX ((1 - t) • z + t • w)) a cols).det
    rw [heval]
    congr 1
    ext r j
    rw [Matrix.map_apply]
    simp only [Polynomial.coe_evalRingHom, Mpoly, subDiffMatrix, toX, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  obtain ⟨z', hz'_close, hz'_nz⟩ := exists_in_ball_forall_ne_zero F hcont hwit hpoly (fromX x) hε
  refine ⟨toX z', ?_, ?_⟩
  · intro k b r
    have h := hz'_close (e (k, b, r))
    simpa [toX, fromX] using h
  · intro a cols hinj
    exact hz'_nz ⟨a, ⟨cols, hinj⟩⟩

/-- Perturb a single vector `u₀ ∈ ℝ^{n+1}` slightly so that `u - y₀` lies outside the linear span
of every `n`-tuple of columns from `V : ι → (Fin (n + 1) → ℝ)` (assuming every `n + 1` columns
have non-zero determinant, or simply each `n`-tuple is linearly independent). -/
lemma exists_vec_avoiding_n_spans {n : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → (Fin (n + 1) → ℝ))
    (hspan : ∀ f : Fin n → ι, Function.Injective f →
      ∃ w : Fin (n + 1) → ℝ,
        (Matrix.of (fun r (j : Fin (n + 1)) =>
          if h : j.1 < n then V (f ⟨j.1, h⟩) r else w r)).det ≠ 0)
    (y₀ u₀ : Fin (n + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Fin (n + 1) → ℝ,
      (∀ r, |u r - u₀ r| < ε) ∧
      ∀ (f : Fin n → ι), Function.Injective f →
        (Matrix.of (fun r (j : Fin (n + 1)) =>
          if h : j.1 < n then V (f ⟨j.1, h⟩) r else (u - y₀) r)).det ≠ 0 := by
  classical
  let κ := {f : Fin n → ι // Function.Injective f}
  let F : κ → (Fin (n + 1) → ℝ) → ℝ := fun f u =>
    (Matrix.of (fun r (j : Fin (n + 1)) =>
      if h : j.1 < n then V (f.1 ⟨j.1, h⟩) r else (u - y₀) r)).det
  have hcont : ∀ f : κ, Continuous (F f) := by
    intro f
    apply Continuous.matrix_det
    refine continuous_pi fun r => continuous_pi fun j => ?_
    by_cases h : j.1 < n
    · simp only [Matrix.of_apply, h, dite_true]; exact continuous_const
    · simp only [Matrix.of_apply, h, dite_false]
      exact (continuous_apply r).sub continuous_const
  have hwit : ∀ f : κ, ∃ w, F f w ≠ 0 := by
    intro f
    obtain ⟨w, hw⟩ := hspan f.1 f.2
    refine ⟨w + y₀, ?_⟩
    simpa [F] using hw
  have hpoly : ∀ (f : κ) (z w : Fin (n + 1) → ℝ),
      ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = F f ((1 - t) • z + t • w) := by
    intro f z w
    let Mpoly : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial ℝ) := fun r j =>
      if h : j.1 < n then Polynomial.C (V (f.1 ⟨j.1, h⟩) r)
      else Polynomial.C (z r - y₀ r) + Polynomial.X * Polynomial.C (w r - z r)
    refine ⟨Mpoly.det, fun t => ?_⟩
    have heval : (Polynomial.evalRingHom t) Mpoly.det =
        (Mpoly.map (Polynomial.evalRingHom t)).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change (Polynomial.evalRingHom t) Mpoly.det =
      (Matrix.of (fun r (j : Fin (n + 1)) =>
        if h : j.1 < n then V (f.1 ⟨j.1, h⟩) r else (((1 - t) • z + t • w) - y₀) r)).det
    rw [heval]
    congr 1
    ext r j
    rw [Matrix.map_apply]
    by_cases h : j.1 < n
    · simp only [Polynomial.coe_evalRingHom, Mpoly, Matrix.of_apply, h, dite_true, Polynomial.eval_C]
    · simp only [Polynomial.coe_evalRingHom, Mpoly, Matrix.of_apply, h, dite_false,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨u, hu_close, hu_nz⟩ := exists_in_ball_forall_ne_zero F hcont hwit hpoly u₀ hε
  exact ⟨u, hu_close, fun f hf => hu_nz ⟨f, hf⟩⟩

/- ### Section 3: Kernel space W and the 3^(n-2) odd-parity chamber theorem -/

/-- The kernel subspace `W` of sum-zero coefficients annihilating `x`. -/
def gridKernel {n : ℕ} (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)) :
    Submodule ℝ (Fin n → Fin 3 → ℝ) where
  carrier := {α | (∀ k : Fin n, ∑ b : Fin 3, α k b = 0) ∧
    ∑ k : Fin n, ∑ b : Fin 3, α k b • x k b = 0}
  add_mem' {α β} hα hβ := by
    refine ⟨fun k => ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hα.1 k, hβ.1 k]
    · simp [add_smul, Finset.sum_add_distrib, hα.2, hβ.2]
  zero_mem' := by simp
  smul_mem' c {α} hα := by
    refine ⟨fun k => ?_, ?_⟩
    · simp [← Finset.mul_sum, hα.1 k]
    · simp [mul_smul, ← Finset.smul_sum, hα.2]

/-- A canonical non-equal element of `Fin 3`. -/
def otherFin3 (a : Fin 3) : {b : Fin 3 // b ≠ a} :=
  if h : a = 0 then ⟨1, by rw [h]; decide⟩ else ⟨0, Ne.symm h⟩

/-- Expressing the grid sum of a sum-zero family relative to any apex `a`. -/
lemma sum_grid_eq_apex_diff {n : ℕ} {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)}
    {α : Fin n → Fin 3 → ℝ} (hzero : ∀ k : Fin n, ∑ b : Fin 3, α k b = 0)
    (a : Fin n → Fin 3) :
    ∑ k : Fin n, ∑ b : Fin 3, α k b • x k b =
      ∑ p : NonApexIdx n a, α p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a p.1.1)) := by
  classical
  have hinner : ∀ k : Fin n,
      ∑ b : Fin 3, α k b • x k b =
        ∑ b ∈ Finset.univ.erase (a k), α k b • (x k b - x k (a k)) := by
    intro k
    have h1 : α k (a k) = -∑ b ∈ Finset.univ.erase (a k), α k b := by
      have := hzero k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a k))] at this
      linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a k)), h1]
    simp only [smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
    abel
  simp_rw [hinner]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun q => if h : q.2 ≠ a q.1 then ⟨(q.1, q.2), h⟩ else ⟨(q.1, (otherFin3 (a q.1)).1), (otherFin3 (a q.1)).2⟩)
    (fun p => ⟨p.1.1, p.1.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro q _; exact Finset.mem_univ _
  · intro p _; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩
  · intro q hq
    have hne : q.2 ≠ a q.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
    simp [hne]
  · intro p _
    simp [p.2]
  · intro q hq
    have hne : q.2 ≠ a q.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
    simp [hne]

/-- The non-apex index type has cardinality `2 * n`. -/
lemma card_nonApexIdx {n : ℕ} (a : Fin n → Fin 3) : Fintype.card (NonApexIdx n a) = 2 * n := by
  classical
  have heq : Fintype.card (NonApexIdx n a) =
      (Finset.univ.sigma fun k : Fin n => Finset.univ.erase (a k)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_nbij'
      (fun p => ⟨p.1.1, p.1.2⟩)
      (fun q => if h : q.2 ≠ a q.1 then ⟨(q.1, q.2), h⟩ else ⟨(q.1, (otherFin3 (a q.1)).1), (otherFin3 (a q.1)).2⟩)
      ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩
    · intro q _; exact Finset.mem_univ _
    · intro p _; simp [p.2]
    · intro q hq
      have hne : q.2 ≠ a q.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
      simp [hne]
  rw [heq, Finset.card_sigma]
  have hcard : ∀ k : Fin n, (Finset.univ.erase (a k)).card = 2 := fun k => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp [hcard, mul_comm]

/-- If `x` is generic and `α ∈ gridKernel x` vanishes outside `≤ n + 1` non-apex indices of some
apex `a`, then `α = 0`. -/
lemma eq_zero_of_support_le {n : ℕ} {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)}
    (hgen : IsGenericGrid x) {α : Fin n → Fin 3 → ℝ} (hα : α ∈ gridKernel x)
    (a : Fin n → Fin 3) (S : Finset (NonApexIdx n a)) (hScard : S.card ≤ n + 1)
    (hsupp : ∀ p : NonApexIdx n a, p ∉ S → α p.1.1 p.1.2 = 0) :
    α = 0 := by
  classical
  have h2n : Fintype.card (NonApexIdx n a) = 2 * n := card_nonApexIdx a
  by_cases hn0 : n = 0
  · subst hn0
    ext k; exact Fin.elim0 k
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hle_univ : n + 1 ≤ Fintype.card (NonApexIdx n a) := by
    rw [h2n]; exact hn1
  obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hScard hle_univ
  let eqv : Fin (n + 1) ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'card])).symm
  let cols : Fin (n + 1) → NonApexIdx n a := fun j => (eqv j).1
  have hinj : Function.Injective cols := fun j₁ j₂ h =>
    eqv.injective (Subtype.ext h)
  have hdet : (subDiffMatrix x a cols).det ≠ 0 := hgen a cols hinj
  let v : Fin (n + 1) → ℝ := fun j => α (cols j).1.1 (cols j).1.2
  have hmv : (subDiffMatrix x a cols).mulVec v = 0 := by
    ext r
    have hsum0 : (∑ p : NonApexIdx n a, α p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a p.1.1))) r = 0 := by
      rw [← sum_grid_eq_apex_diff hα.1 a, hα.2]; rfl
    have hsumS' : (∑ p ∈ S', α p.1.1 p.1.2 * (x p.1.1 p.1.2 r - x p.1.1 (a p.1.1) r)) = 0 := by
      have hsub := Finset.sum_subset (Finset.subset_univ S')
        (f := fun p : NonApexIdx n a => α p.1.1 p.1.2 * (x p.1.1 p.1.2 r - x p.1.1 (a p.1.1) r))
        (fun p _ hp => by rw [hsupp p (fun hpS => hp (hSS' hpS)), zero_mul])
      rw [hsub]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum0
    simp only [Matrix.mulVec, dotProduct, subDiffMatrix, v, Pi.zero_apply]
    rw [← hsumS']
    have hrew : ∑ j : Fin (n + 1), (x (cols j).1.1 (cols j).1.2 r - x (cols j).1.1 (a (cols j).1.1) r) *
        α (cols j).1.1 (cols j).1.2 =
        ∑ j : Fin (n + 1), α (cols j).1.1 (cols j).1.2 *
          (x (cols j).1.1 (cols j).1.2 r - x (cols j).1.1 (a (cols j).1.1) r) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hrew, ← Finset.sum_attach S']
    exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hv0 : v = 0 := by
    have hU : IsUnit (subDiffMatrix x a cols) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinv : (subDiffMatrix x a cols)⁻¹ * (subDiffMatrix x a cols) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
    calc v = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((subDiffMatrix x a cols)⁻¹ * (subDiffMatrix x a cols)).mulVec v := by rw [hinv]
      _ = (subDiffMatrix x a cols)⁻¹.mulVec ((subDiffMatrix x a cols).mulVec v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  ext k b
  by_cases hba : b = a k
  · subst hba
    have hsum0 := hα.1 k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a k))] at hsum0
    have hrest : ∑ c ∈ Finset.univ.erase (a k), α k c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hne : c ≠ a k := (Finset.mem_erase.mp hc).1
      let p : NonApexIdx n a := ⟨(k, c), hne⟩
      by_cases hp : p ∈ S'
      · have := congrFun hv0 (eqv.symm ⟨p, hp⟩)
        simpa [v, cols, p] using this
      · exact hsupp p (fun hpS => hp (hSS' hpS))
    rw [hrest, add_zero] at hsum0
    exact hsum0
  · let p : NonApexIdx n a := ⟨(k, b), hba⟩
    by_cases hp : p ∈ S'
    · have := congrFun hv0 (eqv.symm ⟨p, hp⟩)
      simpa [v, cols, p] using this
    · exact hsupp p (fun hpS => hp (hSS' hpS))

/-- For a generic grid `x` with `n ≥ 1`, `finrank ℝ (gridKernel x) = n - 1`. -/
lemma finrank_gridKernel {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)} (hgen : IsGenericGrid x) :
    Module.finrank ℝ (gridKernel x) = n - 1 := by
  classical
  let a₀ : Fin n → Fin 3 := fun _ => 0
  have h2n : Fintype.card (NonApexIdx n a₀) = 2 * n := card_nonApexIdx a₀
  -- Linear map Φ : (NonApexIdx n a₀ → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)
  let Φ : (NonApexIdx n a₀ → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun u => ∑ p : NonApexIdx n a₀, u p • (x p.1.1 p.1.2 - x p.1.1 0)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [mul_smul, ← Finset.smul_sum] }
  have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
  have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
  let liftU : (NonApexIdx n a₀ → ℝ) → (Fin n → Fin 3 → ℝ) := fun u k b =>
    if hb : b = 0 then -(u ⟨(k, 1), h1ne0⟩ + u ⟨(k, 2), h2ne0⟩)
    else u ⟨(k, b), hb⟩
  have hliftU_zero : ∀ u k, ∑ b : Fin 3, liftU u k b = 0 := fun u k => by
    simp only [Fin.sum_univ_three, liftU, dite_true, h1ne0, h2ne0, dite_false]
    ring
  -- Equivalence between gridKernel x and LinearMap.ker Φ
  let eKer : gridKernel x ≃ₗ[ℝ] LinearMap.ker Φ :=
    { toFun := fun α => ⟨fun p => α.1 p.1.1 p.1.2, by
        rw [LinearMap.mem_ker]
        have h := sum_grid_eq_apex_diff (x := x) α.2.1 a₀
        rw [α.2.2] at h
        exact h.symm⟩
      invFun := fun u => ⟨liftU u.1, by
        refine ⟨hliftU_zero u.1, ?_⟩
        rw [sum_grid_eq_apex_diff (hliftU_zero u.1) a₀]
        have heq : ∑ p : NonApexIdx n a₀, liftU u.1 p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a₀ p.1.1)) =
            Φ u.1 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hne : p.1.2 ≠ 0 := p.2
          simp [liftU, hne, a₀]
        rw [heq]
        exact LinearMap.mem_ker.mp u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun α => by
        ext k b
        by_cases hb : b = 0
        · subst hb
          have h0 : α.1 k 0 + α.1 k 1 + α.1 k 2 = 0 := by
            simpa [Fin.sum_univ_three] using α.2.1 k
          simp only [liftU, dite_true]
          linarith
        · simp [liftU, hb]
      right_inv := fun u => by
        ext p
        have hne : p.1.2 ≠ 0 := p.2
        simp [liftU, hne] }
  -- Φ is surjective because any n + 1 columns have det ≠ 0
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hle : n + 1 ≤ Fintype.card (NonApexIdx n a₀) := by rw [h2n]; omega
    obtain ⟨S', _, hS'card⟩ := Finset.exists_superset_card_eq
      (s := (∅ : Finset (NonApexIdx n a₀))) (by simp) hle
    let eqv : Fin (n + 1) ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'card])).symm
    let cols : Fin (n + 1) → NonApexIdx n a₀ := fun j => (eqv j).1
    have hinj : Function.Injective cols := fun j₁ j₂ h => eqv.injective (Subtype.ext h)
    have hdet : (subDiffMatrix x a₀ cols).det ≠ 0 := hgen a₀ cols hinj
    let c : Fin (n + 1) → ℝ := (subDiffMatrix x a₀ cols)⁻¹.mulVec v
    let u : NonApexIdx n a₀ → ℝ := fun p => if hp : p ∈ S' then c (eqv.symm ⟨p, hp⟩) else 0
    refine ⟨u, ?_⟩
    ext r
    have hmul : (subDiffMatrix x a₀ cols).mulVec c = v := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [← congrFun hmul r]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, subDiffMatrix]
    have hsub : ∑ p : NonApexIdx n a₀, u p * (x p.1.1 p.1.2 r - x p.1.1 0 r) =
        ∑ p ∈ S', u p * (x p.1.1 p.1.2 r - x p.1.1 0 r) :=
      (Finset.sum_subset (Finset.subset_univ S')
        (f := fun p : NonApexIdx n a₀ => u p * (x p.1.1 p.1.2 r - x p.1.1 0 r))
        (fun p _ hp => by simp [u, hp])).symm
    rw [hsub, ← Finset.sum_attach S', ← Finset.univ_eq_attach]
    refine (Fintype.sum_equiv eqv.symm _ _ fun p => ?_)
    dsimp only [u, cols, a₀]
    simp only [p.2, dite_true, Equiv.apply_symm_apply]
    ring
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, h2n] at hrn
  rw [eKer.finrank_eq]
  omega

/-- Helper: if `f : Fin 3 → ℝ` sums to `0` and vanishes at two distinct points, it vanishes everywhere. -/
lemma fin3_eq_zero_of_two_zeros {f : Fin 3 → ℝ} (hsum : f 0 + f 1 + f 2 = 0)
    {a b : Fin 3} (hab : a ≠ b) (ha : f a = 0) (hb : f b = 0) (c : Fin 3) : f c = 0 := by
  by_cases hca : c = a
  · exact hca ▸ ha
  · by_cases hcb : c = b
    · exact hcb ▸ hb
    · have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · rfl
        · simp [Ne.symm hcb]
        · simp [hab, Ne.symm hca]
      have hs : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f
      rw [← huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hs
      · linarith
      · simp [Ne.symm hcb]
      · simp [hab, Ne.symm hca]

/-- Helper: if `f : Fin 3 → ℝ` sums to `0`, vanishes at `t`, and is non-zero elsewhere,
it has a unique positive entry `b₀ ≠ t` and all other entries are `≤ 0`. -/
lemma fin3_pos_of_one_zero {f : Fin 3 → ℝ} (hsum : f 0 + f 1 + f 2 = 0)
    {t : Fin 3} (ht : f t = 0) (hnz : ∀ b ≠ t, f b ≠ 0) :
    ∃ b₀ : Fin 3, b₀ ≠ t ∧ 0 < f b₀ ∧ ∀ b ≠ b₀, f b ≤ 0 := by
  match t with
  | 0 =>
    rcases lt_or_gt_of_ne (hnz 1 (by decide)) with h1' | h1'
    · refine ⟨2, by decide, by linarith, fun b hb => ?_⟩
      match b with | 0 => linarith | 1 => linarith | 2 => exact absurd rfl hb
    · refine ⟨1, by decide, h1', fun b hb => ?_⟩
      match b with | 0 => linarith | 1 => exact absurd rfl hb | 2 => linarith
  | 1 =>
    rcases lt_or_gt_of_ne (hnz 0 (by decide)) with h0' | h0'
    · refine ⟨2, by decide, by linarith, fun b hb => ?_⟩
      match b with | 0 => linarith | 1 => linarith | 2 => exact absurd rfl hb
    · refine ⟨0, by decide, h0', fun b hb => ?_⟩
      match b with | 0 => exact absurd rfl hb | 1 => linarith | 2 => linarith
  | 2 =>
    rcases lt_or_gt_of_ne (hnz 0 (by decide)) with h0' | h0'
    · refine ⟨1, by decide, by linarith, fun b hb => ?_⟩
      match b with | 0 => linarith | 1 => exact absurd rfl hb | 2 => linarith
    · refine ⟨0, by decide, h0', fun b hb => ?_⟩
      match b with | 0 => exact absurd rfl hb | 1 => linarith | 2 => linarith

/-- Helper: `∑ k : Fin n, (if k.1 < n - 2 then 1 else 2) = n + 2` for `n ≥ 2`. -/
lemma sum_lt_sub_two {n : ℕ} (hn : 2 ≤ n) :
    ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else 2) = n + 2 := by
  classical
  let s1 := Finset.univ.filter (fun k : Fin n => k.1 < n - 2)
  let s2 := Finset.univ.filter (fun k : Fin n => ¬ k.1 < n - 2)
  have hsplit : ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else 2) = s1.card + s2.card * 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.1 < n - 2)]
    have h1 : ∑ k ∈ s1, (if k.1 < n - 2 then (1 : ℕ) else 2) = s1.card := by
      rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_filter.mp hk).2)]
      simp [s1]
    have h2 : ∑ k ∈ s2, (if k.1 < n - 2 then (1 : ℕ) else 2) = s2.card * 2 := by
      rw [Finset.sum_congr rfl (fun k hk => if_neg (Finset.mem_filter.mp hk).2)]
      simp [s2]
    exact congrArg₂ (· + ·) h1 h2
  have hc1 : s1.card = n - 2 := by
    let emb : Fin (n - 2) → Fin n := fun j => ⟨j.1, by omega⟩
    have hinj : Function.Injective emb := fun j₁ j₂ h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have heq : s1 = Finset.univ.image emb := by
      ext k; simp only [s1, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨k.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hc2 : s1.card + s2.card = n := by
    have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun k : Fin n => k.1 < n - 2) (f := fun _ => (1 : ℕ))
    simpa [s1, s2] using h1
  omega

/-- Auxiliary: for a generic grid `x` with `n ≥ 2` and a door tuple `T : Fin (n - 2) → Fin 3`,
the subspace `W_T = {α ∈ W | ∀ j, α (cast j) (T j) = 0}` has a non-zero element, and any two
elements are scalar multiples; moreover every non-zero element is non-zero on all unforced entries. -/
lemma doorSubspace_props {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)} (hgen : IsGenericGrid x)
    (T : Fin (n - 2) → Fin 3) :
    (∃ v ∈ gridKernel x, v ≠ 0 ∧ ∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) ∧
    (∀ v ∈ gridKernel x, (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) →
      v ≠ 0 →
      (∀ (j : Fin (n - 2)) (b : Fin 3), b ≠ T j → v ⟨j.1, by omega⟩ b ≠ 0) ∧
      (∀ (b : Fin 3), v ⟨n - 2, by omega⟩ b ≠ 0) ∧
      (∀ (b : Fin 3), v ⟨n - 1, by omega⟩ b ≠ 0)) ∧
    (∀ v₁ ∈ gridKernel x, ∀ v₂ ∈ gridKernel x,
      (∀ j : Fin (n - 2), v₁ ⟨j.1, by omega⟩ (T j) = 0) →
      (∀ j : Fin (n - 2), v₂ ⟨j.1, by omega⟩ (T j) = 0) →
      v₁ ≠ 0 → ∃ c : ℝ, v₂ = c • v₁) := by
  classical
  -- Helper: if v ∈ W_T also vanishes at one extra unforced (k', b'), then v = 0
  have hvanish : ∀ (v : Fin n → Fin 3 → ℝ), v ∈ gridKernel x →
      (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) →
      ∀ (k' : Fin n) (b' : Fin 3),
        (∀ (h : k'.1 < n - 2), b' ≠ T ⟨k'.1, h⟩) →
        v k' b' = 0 → v = 0 := by
    intro v hv hT k' b' hne hzero'
    -- Pick an apex a such that all remaining non-zero entries fit inside ≤ n + 1 non-apex cols!
    -- For each j < n - 2: pick a_j ≠ T j (and if k' = j, pick a_j ≠ T j, b' so BOTH T j and b' are non-apex? Wait: if k' = j, v k' has BOTH T j and b' zero, so v k' = 0 identically!)
    -- For k ∈ {n-2, n-1}: if k = k', pick a_k ≠ b' (so b' is a non-apex zero, leaving 1 col!); else pick a_k = 0 (leaving 2 cols).
    let a : Fin n → Fin 3 := fun k =>
      if hk : k.1 < n - 2 then
        if T ⟨k.1, hk⟩ = 0 then 1 else 0
      else if k = k' then
        if b' = 0 then 1 else 0
      else 0
    -- Verify for every k < n - 2, T k ≠ a k
    have hTa : ∀ j : Fin (n - 2), T j ≠ a ⟨j.1, by omega⟩ := by
      intro j
      simp only [a, j.2, dite_true]
      split_ifs with h0
      · rw [h0]; decide
      · exact h0
    -- Build the support set S of non-apex indices where v is NOT forced to 0
    let S : Finset (NonApexIdx n a) := Finset.univ.filter fun p =>
      ¬ (∃ (h : p.1.1.1 < n - 2), p.1.2 = T ⟨p.1.1.1, h⟩) ∧ ¬ (p.1.1 = k' ∧ p.1.2 = b')
    have hsupp : ∀ p : NonApexIdx n a, p ∉ S → v p.1.1 p.1.2 = 0 := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases h1 : ∃ (h : p.1.1.1 < n - 2), p.1.2 = T ⟨p.1.1.1, h⟩
      · rcases h1 with ⟨h, hb⟩
        rw [hb]; exact hT ⟨p.1.1.1, h⟩
      · have h2 : p.1.1 = k' ∧ p.1.2 = b' := by tauto
        rw [h2.1, h2.2]; exact hzero'
    by_cases hk'_lt : k'.1 < n - 2
    · -- Then v k' (T k') = 0 and v k' b' = 0 with b' ≠ T k', so v k' = 0 identically!
      have hvk'_all : ∀ c : Fin 3, v k' c = 0 := fun c =>
        fin3_eq_zero_of_two_zeros (by simpa [Fin.sum_univ_three] using hv.1 k')
          (hne hk'_lt) hzero' (hT ⟨k'.1, hk'_lt⟩) c
      let S1 : Finset (NonApexIdx n a) := Finset.univ.filter fun p =>
        p.1.1 ≠ k' ∧ ¬ (∃ (h : p.1.1.1 < n - 2), p.1.2 = T ⟨p.1.1.1, h⟩)
      have hsupp1 : ∀ p : NonApexIdx n a, p ∉ S1 → v p.1.1 p.1.2 = 0 := by
        intro p hp
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        by_cases h1 : p.1.1 = k'
        · rw [h1]; exact hvk'_all p.1.2
        · have h2 : ∃ (h : p.1.1.1 < n - 2), p.1.2 = T ⟨p.1.1.1, h⟩ := by tauto
          rcases h2 with ⟨h, hb⟩
          rw [hb]; exact hT ⟨p.1.1.1, h⟩
      have hcard1 : S1.card ≤ n + 1 := by
        -- Sum over k : Fin n of #{b ≠ a k | (k, b) ∈ S1}
        have hfib : S1.card = ∑ k : Fin n, (S1.filter (fun p => p.1.1 = k)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp
          · intro k₁ _ k₂ _ hne
            exact Finset.disjoint_left.mpr fun p h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib]
        have hbound : ∀ k : Fin n, (S1.filter (fun p => p.1.1 = k)).card ≤
            if k = k' then 0 else if k.1 < n - 2 then 1 else 2 := by
          intro k
          split_ifs with h1 h2
          · rw [h1]
            have : S1.filter (fun p => p.1.1 = k') = ∅ := by
              ext p
              simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              rintro ⟨⟨hne, _⟩, heq⟩
              exact hne heq
            simp [this]
          · -- k < n - 2, k ≠ k': at most 1 non-apex element since T k is excluded
            let b0 : Fin 3 := T ⟨k.1, h2⟩
            have hsub : (S1.filter (fun p => p.1.1 = k)).image (fun p => p.1.2) ⊆
                (Finset.univ.erase (a k)).erase b0 := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpS := (Finset.mem_filter.mp hp).1
              have hpk : p.1.1 = k := (Finset.mem_filter.mp hp).2
              have hpne : p.1.2 ≠ a k := by rw [← hpk]; exact p.2
              have hpT : p.1.2 ≠ b0 := by
                intro heq
                have := (Finset.mem_filter.mp hpS).2.2
                apply this
                refine ⟨by omega, ?_⟩
                simpa [b0, hpk] using heq
              exact Finset.mem_erase.mpr ⟨hpT, Finset.mem_erase.mpr ⟨hpne, Finset.mem_univ _⟩⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S1.filter (fun p => p.1.1 = k)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              have h1k := (Finset.mem_filter.mp hp₁).2
              have h2k := (Finset.mem_filter.mp hp₂).2
              exact Subtype.ext (Prod.ext (h1k.trans h2k.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            have hTmem : b0 ∈ Finset.univ.erase (a k) :=
              Finset.mem_erase.mpr ⟨hTa ⟨k.1, h2⟩, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hTmem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin] at hle
            exact hle
          · -- k ≥ n - 2: at most 2 non-apex elements
            have hsub : (S1.filter (fun p => p.1.1 = k)).image (fun p => p.1.2) ⊆
                Finset.univ.erase (a k) := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpk : p.1.1 = k := (Finset.mem_filter.mp hp).2
              exact Finset.mem_erase.mpr ⟨by rw [← hpk]; exact p.2, Finset.mem_univ _⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S1.filter (fun p => p.1.1 = k)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
            exact hle
        calc ∑ k : Fin n, (S1.filter (fun p => p.1.1 = k)).card
            ≤ ∑ k : Fin n, (if k = k' then 0 else if k.1 < n - 2 then 1 else 2) :=
              Finset.sum_le_sum fun k _ => hbound k
          _ = n + 1 := by
              have hadd : (∑ k : Fin n, (if k = k' then (0 : ℕ) else if k.1 < n - 2 then 1 else 2)) + 1 =
                  ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else 2) := by
                have h1 : (1 : ℕ) = ∑ k : Fin n, if k = k' then 1 else 0 := by simp
                rw [h1, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : k = k'
                · rw [hk]; simp [hk'_lt]
                · simp [hk]
              have htot := sum_lt_sub_two hn
              omega
          _ ≤ n + 1 := le_rfl
      exact eq_zero_of_support_le hgen hv a S1 hcard1 hsupp1
    · -- k' ≥ n - 2: a k' ≠ b', so b' is filtered out from k'!
      have hba' : b' ≠ a k' := by
        simp only [a, hk'_lt, dite_false, ite_true]
        split_ifs with h0
        · rw [h0]; decide
        · exact h0
      have hcardS : S.card ≤ n + 1 := by
        have hfib : S.card = ∑ k : Fin n, (S.filter (fun p => p.1.1 = k)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp
          · intro k₁ _ k₂ _ hne
            exact Finset.disjoint_left.mpr fun p h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib]
        have hbound : ∀ k : Fin n, (S.filter (fun p => p.1.1 = k)).card ≤
            if k.1 < n - 2 then 1 else if k = k' then 1 else 2 := by
          intro k
          split_ifs with h1 h2
          · let b0 : Fin 3 := T ⟨k.1, h1⟩
            have hsub : (S.filter (fun p => p.1.1 = k)).image (fun p => p.1.2) ⊆
                (Finset.univ.erase (a k)).erase b0 := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpS := (Finset.mem_filter.mp hp).1
              have hpk : p.1.1 = k := (Finset.mem_filter.mp hp).2
              have hpT : p.1.2 ≠ b0 := fun heq =>
                (Finset.mem_filter.mp hpS).2.1 ⟨by omega, by simpa [b0, hpk] using heq⟩
              exact Finset.mem_erase.mpr ⟨hpT, Finset.mem_erase.mpr
                ⟨by rw [← hpk]; exact p.2, Finset.mem_univ _⟩⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S.filter (fun p => p.1.1 = k)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            have hTmem : b0 ∈ Finset.univ.erase (a k) :=
              Finset.mem_erase.mpr ⟨hTa ⟨k.1, h1⟩, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hTmem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin] at hle
            exact hle
          · rw [h2]
            have hsub : (S.filter (fun p => p.1.1 = k')).image (fun p => p.1.2) ⊆
                (Finset.univ.erase (a k')).erase b' := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpS := (Finset.mem_filter.mp hp).1
              have hpk : p.1.1 = k' := (Finset.mem_filter.mp hp).2
              have hpb : p.1.2 ≠ b' := fun heq => (Finset.mem_filter.mp hpS).2.2 ⟨hpk, heq⟩
              exact Finset.mem_erase.mpr ⟨hpb, Finset.mem_erase.mpr
                ⟨by rw [← hpk]; exact p.2, Finset.mem_univ _⟩⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S.filter (fun p => p.1.1 = k')) := by
              intro p₁ hp₁ p₂ hp₂ heq
              exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            have hbmem : b' ∈ Finset.univ.erase (a k') :=
              Finset.mem_erase.mpr ⟨hba', Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin] at hle
            exact hle
          · have hsub : (S.filter (fun p => p.1.1 = k)).image (fun p => p.1.2) ⊆
                Finset.univ.erase (a k) := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpk : p.1.1 = k := (Finset.mem_filter.mp hp).2
              exact Finset.mem_erase.mpr ⟨by rw [← hpk]; exact p.2, Finset.mem_univ _⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S.filter (fun p => p.1.1 = k)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
            exact hle
        have hadd : (∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else if k = k' then 1 else 2)) + 1 =
            ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else 2) := by
          have h1 : (1 : ℕ) = ∑ k : Fin n, if k = k' then 1 else 0 := by simp
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = k'
          · rw [hk]; simp [hk'_lt]
          · simp [hk]
        have htot := sum_lt_sub_two hn
        calc ∑ k : Fin n, (S.filter (fun p => p.1.1 = k)).card
            ≤ ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else if k = k' then 1 else 2) :=
              Finset.sum_le_sum fun k _ => hbound k
          _ = n + 1 := by omega
      exact eq_zero_of_support_le hgen hv a S hcardS hsupp
  -- Now derive all 3 conclusions!
  refine ⟨?_, ?_, ?_⟩
  · -- Existence of non-zero v ∈ W_T via rank-nullity on W → ℝ^{n-2}
    let L : gridKernel x →ₗ[ℝ] (Fin (n - 2) → ℝ) :=
      { toFun := fun α j => α.1 ⟨j.1, by omega⟩ (T j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hW := finrank_gridKernel (by omega) hgen
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ n - 2 := by
      calc Module.finrank ℝ (LinearMap.range L)
          ≤ Module.finrank ℝ (Fin (n - 2) → ℝ) := Submodule.finrank_le _
        _ = n - 2 := by rw [Module.finrank_pi, Fintype.card_fin]
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
    have hne_bot : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      omega
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    refine ⟨v.1, v.2, fun h0 => hv_ne (Subtype.ext h0), fun j => ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hv_ker) j
  · -- Non-vanishing of all unforced entries
    intro v hv hT hv_ne
    refine ⟨fun j b hb h0 => hv_ne (hvanish v hv hT ⟨j.1, by omega⟩ b (fun _ => hb) h0),
      fun b h0 => hv_ne (hvanish v hv hT ⟨n - 2, by omega⟩ b (fun h => by dsimp at h; omega) h0),
      fun b h0 => hv_ne (hvanish v hv hT ⟨n - 1, by omega⟩ b (fun h => by dsimp at h; omega) h0)⟩
  · -- 1-dimensionality: v₂ = c • v₁
    intro v₁ hv₁ v₂ hv₂ hT₁ hT₂ hv₁_ne
    have hnz : v₁ ⟨n - 1, by omega⟩ 0 ≠ 0 :=
      fun h0 => hv₁_ne (hvanish v₁ hv₁ hT₁ ⟨n - 1, by omega⟩ 0 (fun h => by dsimp at h; omega) h0)
    let c : ℝ := v₂ ⟨n - 1, by omega⟩ 0 / v₁ ⟨n - 1, by omega⟩ 0
    refine ⟨c, ?_⟩
    have hdiff : v₂ - c • v₁ ∈ gridKernel x := (gridKernel x).sub_mem hv₂ ((gridKernel x).smul_mem c hv₁)
    have hTdiff : ∀ j : Fin (n - 2), (v₂ - c • v₁) ⟨j.1, by omega⟩ (T j) = 0 := fun j => by
      simp [hT₁ j, hT₂ j]
    have h0 : (v₂ - c • v₁) ⟨n - 1, by omega⟩ 0 = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
      field_simp [hnz]
      ring
    have heq0 := hvanish (v₂ - c • v₁) hdiff hTdiff ⟨n - 1, by omega⟩ 0 (fun h => by dsimp at h; omega) h0
    exact sub_eq_zero.mp heq0

/-- A triple of non-zero reals summing to `0` has either a unique negative entry or a unique
positive entry. -/
lemma sum_three_zero_sign_type {a b c : ℝ} (hsum : a + b + c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∃! i : Fin 3, (![a, b, c] i) < 0) ∨ (∃! i : Fin 3, 0 < (![a, b, c] i)) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
  rcases lt_or_gt_of_ne hb with hb' | hb' <;>
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · linarith
  · right; refine ⟨2, hc', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · right; refine ⟨1, hb', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · left; refine ⟨0, ha', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · right; refine ⟨0, ha', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · left; refine ⟨1, hb', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · left; refine ⟨2, hc', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · linarith

/-- Door ray predicate for an apex `a : Fin n → Fin 3` and door tuple `T : Fin (n - 2) → Fin 3`. -/
def IsDoorRay {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ))
    (a : Fin n → Fin 3) (T : Fin (n - 2) → Fin 3) : Prop :=
  (∀ j : Fin (n - 2), T j ≠ a ⟨j.1, by omega⟩) ∧
  ∃ v ∈ gridKernel x, v ≠ 0 ∧
    (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) ∧
    (∀ (k : Fin n) (b : Fin 3), b ≠ a k →
      if k = ⟨n - 1, by omega⟩ then 0 ≤ v k b else v k b ≤ 0)

/-- The `3^(n - 2)` odd-parity chamber theorem: every generic shattered `3^n` grid in `ℝ^{n+1}`
(`n ≥ 2`) admits an apex `a*` with an odd number of door rays. -/
lemma exists_odd_door_rays_apex {n : ℕ} (hn : 2 ≤ n)
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C)
    {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)}
    {y : Set (Fin n → Fin 3) → (Fin (n + 1) → ℝ)}
    (hxy : ∀ i s, y s + gridPt x i ∈ C ↔ i ∈ s)
    (hgen : IsGenericGrid x) :
    ∃ a : Fin n → Fin 3,
      Odd (Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T}) := by
  classical
  -- Step 1: For every T, show there exists a UNIQUE apex a such that IsDoorRay hn x a T!
  have huniq : ∀ T : Fin (n - 2) → Fin 3, ∃! a : Fin n → Fin 3, IsDoorRay hn x a T := by
    intro T
    obtain ⟨⟨v₀, hv₀_mem, hv₀_ne, hv₀_T⟩, hnz_all, h1d⟩ := doorSubspace_props hn hgen T
    obtain ⟨hnz_j, hnz_1, hnz_0⟩ := hnz_all v₀ hv₀_mem hv₀_T hv₀_ne
    -- Check sign types of k₁ = n - 2 and k₀ = n - 1 on v₀
    let k₁ : Fin n := ⟨n - 2, by omega⟩
    let k₀ : Fin n := ⟨n - 1, by omega⟩
    have hsum1 : v₀ k₁ 0 + v₀ k₁ 1 + v₀ k₁ 2 = 0 := by
      simpa [Fin.sum_univ_three] using hv₀_mem.1 k₁
    have hsum0 : v₀ k₀ 0 + v₀ k₀ 1 + v₀ k₀ 2 = 0 := by
      simpa [Fin.sum_univ_three] using hv₀_mem.1 k₀
    have ht1 := sum_three_zero_sign_type hsum1 (hnz_1 0) (hnz_1 1) (hnz_1 2)
    have ht0 := sum_three_zero_sign_type hsum0 (hnz_0 0) (hnz_0 1) (hnz_0 2)
    -- Helper: cannot have both k₁ and k₀ with unique negative entry (else contradicts extremality!)
    have hno_both_neg : ∀ v ∈ gridKernel x, (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) →
        v ≠ 0 →
        (∃ b₁ : Fin 3, ∀ b ≠ b₁, 0 < v k₁ b) →
        (∃ b₀ : Fin 3, ∀ b ≠ b₀, 0 < v k₀ b) → False := by
      intro v hv hTv hv_ne ⟨b₁, hb₁⟩ ⟨b₀, hb₀⟩
      obtain ⟨hnz_jv, _, _⟩ := hnz_all v hv hTv hv_ne
      have hex_j : ∀ j : Fin (n - 2), ∃ bj : Fin 3, bj ≠ T j ∧ v ⟨j.1, by omega⟩ bj < 0 ∧
          ∀ b ≠ bj, 0 ≤ v ⟨j.1, by omega⟩ b := by
        intro j
        have hsj : (-v ⟨j.1, by omega⟩ 0) + (-v ⟨j.1, by omega⟩ 1) + (-v ⟨j.1, by omega⟩ 2) = 0 := by
          have := hv.1 ⟨j.1, by omega⟩; rw [Fin.sum_univ_three] at this; linarith
        obtain ⟨bj, hbj_ne, hbj_pos, hbj_le⟩ :=
          fin3_pos_of_one_zero (f := fun b => -v ⟨j.1, by omega⟩ b) hsj
            (by simp [hTv j]) (fun b hb => neg_ne_zero.mpr (hnz_jv j b hb))
        exact ⟨bj, hbj_ne, by linarith, fun b hb => by linarith [hbj_le b hb]⟩
      choose bj hbj_ne hbj_neg hbj_ge using hex_j
      let a_bad : Fin n → Fin 3 := fun k =>
        if hk : k.1 < n - 2 then bj ⟨k.1, hk⟩
        else if k = k₁ then b₁
        else b₀
      obtain ⟨w, hw⟩ := exists_strict_normal_of_shatters hC hxy a_bad
      have hsum0 : w (∑ p : NonApexIdx n a_bad, v p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a_bad p.1.1))) = 0 := by
        rw [← sum_grid_eq_apex_diff hv.1 a_bad, hv.2, map_zero]
      rw [map_sum] at hsum0
      have hle : ∀ p : NonApexIdx n a_bad,
          w (v p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a_bad p.1.1))) ≤ 0 := by
        intro p
        rw [map_smul, smul_eq_mul]
        have hw_neg : w (x p.1.1 p.1.2 - x p.1.1 (a_bad p.1.1)) < 0 := hw p.1.1 p.1.2 p.2
        have hv_nn : 0 ≤ v p.1.1 p.1.2 := by
          by_cases hk : p.1.1.1 < n - 2
          · have hne : p.1.2 ≠ bj ⟨p.1.1.1, hk⟩ := by
              have := p.2; simp only [a_bad, hk, dite_true] at this; exact this
            exact hbj_ge ⟨p.1.1.1, hk⟩ p.1.2 hne
          · by_cases hk1 : p.1.1 = k₁
            · have hne : p.1.2 ≠ b₁ := by
                have hnotlt : ¬ k₁.1 < n - 2 := by dsimp [k₁]; omega
                have h2 := p.2
                rw [hk1] at h2
                simpa [a_bad, hnotlt] using h2
              rw [hk1]; exact le_of_lt (hb₁ p.1.2 hne)
            · have hne1 : p.1.1.1 ≠ n - 2 := fun h => hk1 (Fin.ext h)
              have hk0 : p.1.1 = k₀ := Fin.ext (by dsimp [k₀]; omega)
              have hne : p.1.2 ≠ b₀ := by
                have hnotlt : ¬ k₀.1 < n - 2 := by dsimp [k₀]; omega
                have hk01 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
                have h2 := p.2
                rw [hk0] at h2
                simpa [a_bad, hnotlt, hk01] using h2
              rw [hk0]; exact le_of_lt (hb₀ p.1.2 hne)
        exact mul_nonpos_of_nonneg_of_nonpos hv_nn (le_of_lt hw_neg)
      -- Pick one strictly negative term (at k₀, some b ≠ b₀)!
      let b0' : Fin 3 := (otherFin3 b₀).1
      have hb0'_ne : b0' ≠ b₀ := (otherFin3 b₀).2
      have ha_k0 : a_bad k₀ = b₀ := by
        have h1 : ¬ k₀.1 < n - 2 := by dsimp [k₀]; omega
        have h2 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
        simp [a_bad, h1, h2]
      let p0 : NonApexIdx n a_bad := ⟨(k₀, b0'), by rw [ha_k0]; exact hb0'_ne⟩
      have hlt : w (v p0.1.1 p0.1.2 • (x p0.1.1 p0.1.2 - x p0.1.1 (a_bad p0.1.1))) < 0 := by
        rw [map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg (hb₀ b0' hb0'_ne) (hw p0.1.1 p0.1.2 p0.2)
      have hsum_neg : ∑ p : NonApexIdx n a_bad,
          w (v p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a_bad p.1.1))) <
          ∑ _p : NonApexIdx n a_bad, (0 : ℝ) :=
        Finset.sum_lt_sum (fun p _ => hle p) ⟨p0, Finset.mem_univ _, hlt⟩
      simp only [Finset.sum_const_zero] at hsum_neg
      linarith
    -- Helper: convert `∃! i, (![a,b,c] i) < 0` into `∃ b₀, ∀ b ≠ b₀, 0 < v k b`
    have htype_pos : ∀ (v : Fin n → Fin 3 → ℝ) (k : Fin n),
        (∀ b : Fin 3, v k b ≠ 0) →
        (∃! i : Fin 3, (![v k 0, v k 1, v k 2] i) < 0) →
        ∃ b₀ : Fin 3, v k b₀ < 0 ∧ ∀ b ≠ b₀, 0 < v k b := by
      intro v k hnz ⟨b₀, hb₀, huniq'⟩
      refine ⟨b₀, ?_, fun b hb => ?_⟩
      · fin_cases b₀ <;> simpa using hb₀
      · rcases lt_or_gt_of_ne (hnz b) with hlt | hgt
        · exfalso; apply hb; apply huniq'; fin_cases b <;> simpa using hlt
        · exact hgt
    have htype_neg : ∀ (v : Fin n → Fin 3 → ℝ) (k : Fin n),
        (∀ b : Fin 3, v k b ≠ 0) →
        (∃! i : Fin 3, 0 < (![v k 0, v k 1, v k 2] i)) →
        ∃ b₀ : Fin 3, 0 < v k b₀ ∧ ∀ b ≠ b₀, v k b < 0 := by
      intro v k hnz ⟨b₀, hb₀, huniq'⟩
      refine ⟨b₀, ?_, fun b hb => ?_⟩
      · fin_cases b₀ <;> simpa using hb₀
      · rcases lt_or_gt_of_ne (hnz b) with hlt | hgt
        · exact hlt
        · exfalso; apply hb; apply huniq'; fin_cases b <;> simpa using hgt
    -- Choose v* ∈ {v₀, -v₀} with k₀ having unique negative entry and k₁ having unique positive entry!
    have hex_vstar : ∃ v ∈ gridKernel x, v ≠ 0 ∧
        (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) ∧
        (∃ b₀ : Fin 3, v k₀ b₀ < 0 ∧ ∀ b ≠ b₀, 0 < v k₀ b) ∧
        (∃ b₁ : Fin 3, 0 < v k₁ b₁ ∧ ∀ b ≠ b₁, v k₁ b < 0) := by
      rcases ht0 with ht0_neg | ht0_pos <;> rcases ht1 with ht1_neg | ht1_pos
      · obtain ⟨b₀, _, hb₀⟩ := htype_pos v₀ k₀ hnz_0 ht0_neg
        obtain ⟨b₁, _, hb₁⟩ := htype_pos v₀ k₁ hnz_1 ht1_neg
        exact (hno_both_neg v₀ hv₀_mem hv₀_T hv₀_ne ⟨b₁, hb₁⟩ ⟨b₀, hb₀⟩).elim
      · exact ⟨v₀, hv₀_mem, hv₀_ne, hv₀_T,
          htype_pos v₀ k₀ hnz_0 ht0_neg, htype_neg v₀ k₁ hnz_1 ht1_pos⟩
      · -- Flip sign: -v₀!
        obtain ⟨b₀, hb₀_pos, hb₀_neg⟩ := htype_neg v₀ k₀ hnz_0 ht0_pos
        obtain ⟨b₁, hb₁_neg, hb₁_pos⟩ := htype_pos v₀ k₁ hnz_1 ht1_neg
        refine ⟨-v₀, (gridKernel x).neg_mem hv₀_mem, neg_ne_zero.mpr hv₀_ne,
          fun j => by simp [hv₀_T j],
          ⟨b₀, by simp [hb₀_pos], fun b hb => by simp [hb₀_neg b hb]⟩,
          ⟨b₁, by simp [hb₁_neg], fun b hb => by simp [hb₁_pos b hb]⟩⟩
      · -- Both have unique positive entry on v₀ -> both have unique negative entry on -v₀!
        obtain ⟨b₀, _, hb₀_neg⟩ := htype_neg v₀ k₀ hnz_0 ht0_pos
        obtain ⟨b₁, _, hb₁_neg⟩ := htype_neg v₀ k₁ hnz_1 ht1_pos
        exact (hno_both_neg (-v₀) ((gridKernel x).neg_mem hv₀_mem)
          (fun j => by simp [hv₀_T j]) (neg_ne_zero.mpr hv₀_ne)
          ⟨b₁, fun b hb => by simp [hb₁_neg b hb]⟩
          ⟨b₀, fun b hb => by simp [hb₀_neg b hb]⟩).elim
    obtain ⟨vstar, hvs_mem, hvs_ne, hvs_T, ⟨b₀, hb₀_lt, hb₀_gt⟩, ⟨b₁, hb₁_gt, hb₁_lt⟩⟩ := hex_vstar
    obtain ⟨hnz_js, _, _⟩ := hnz_all vstar hvs_mem hvs_T hvs_ne
    -- For each j < n - 2, find unique positive entry of vstar j
    have hex_js : ∀ j : Fin (n - 2), ∃ bj : Fin 3, bj ≠ T j ∧ 0 < vstar ⟨j.1, by omega⟩ bj ∧
        ∀ b ≠ bj, vstar ⟨j.1, by omega⟩ b ≤ 0 := fun j =>
      fin3_pos_of_one_zero (f := vstar ⟨j.1, by omega⟩)
        (by simpa [Fin.sum_univ_three] using hvs_mem.1 ⟨j.1, by omega⟩)
        (hvs_T j) (hnz_js j)
    choose bj hbj_ne hbj_pos hbj_le using hex_js
    let aT : Fin n → Fin 3 := fun k =>
      if hk : k.1 < n - 2 then bj ⟨k.1, hk⟩
      else if k = k₁ then b₁
      else b₀
    refine ⟨aT, ?_, ?_⟩
    · -- Existence: vstar witnesses IsDoorRay hn x aT T
      refine ⟨fun j => by simp only [aT, j.2, dite_true]; exact (hbj_ne j).symm,
        vstar, hvs_mem, hvs_ne, hvs_T, fun k b hba => ?_⟩
      split_ifs with hk0
      · subst hk0
        have ha : aT k₀ = b₀ := by
          have h1 : ¬ k₀.1 < n - 2 := by dsimp [k₀]; omega
          have h2 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
          simp [aT, h1, h2]
        rw [ha] at hba
        exact le_of_lt (hb₀_gt b hba)
      · by_cases hk : k.1 < n - 2
        · simp only [aT, hk, dite_true] at hba
          exact hbj_le ⟨k.1, hk⟩ b hba
        · have hne0 : k.1 ≠ n - 1 := fun h => hk0 (Fin.ext h)
          have hk1 : k = k₁ := Fin.ext (by dsimp [k₁]; omega)
          subst hk1
          have ha : aT k₁ = b₁ := by simp [aT, hk]
          rw [ha] at hba
          exact le_of_lt (hb₁_lt b hba)
    · -- Uniqueness: any a with IsDoorRay hn x a T must equal aT!
      rintro a ⟨hTa, v, hv_mem, hv_ne, hv_T, hv_sgn⟩
      obtain ⟨c, rfl⟩ := h1d vstar hvs_mem v hv_mem hvs_T hv_T hvs_ne
      have hc_ne : c ≠ 0 := fun hc0 => hv_ne (by simp [hc0])
      -- Show c > 0 using k₀!
      have hc_pos : 0 < c := by
        by_contra hc_le
        have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_le) hc_ne
        -- On k₀, v k₀ b ≥ 0 for all b ≠ a k₀, so c * vstar k₀ b ≥ 0, hence vstar k₀ b ≤ 0 for two b's!
        -- Contradicts that vstar k₀ has TWO strictly positive entries!
        have hsum_nn : ∃ b : Fin 3, b ≠ a k₀ ∧ b ≠ b₀ := by
          generalize ha0 : a k₀ = a0
          fin_cases a0 <;> fin_cases b₀
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
        obtain ⟨b, hba, hbb0⟩ := hsum_nn
        have h1 : 0 ≤ (c • vstar) k₀ b := by
          have := hv_sgn k₀ b hba; simpa [k₀] using this
        have h2 : 0 < vstar k₀ b := hb₀_gt b hbb0
        have h3 : c * vstar k₀ b < 0 := mul_neg_of_neg_of_pos hc_neg h2
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        linarith
      -- Now match a k = aT k for every k!
      funext k
      by_cases hk : k.1 < n - 2
      · simp only [aT, hk, dite_true]
        by_contra hne
        have hk0 : k ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
        have h1 : (c • vstar) k (bj ⟨k.1, hk⟩) ≤ 0 := by
          have := hv_sgn k (bj ⟨k.1, hk⟩) (Ne.symm hne)
          simpa [k₀, hk0] using this
        have h2 : 0 < c * vstar k (bj ⟨k.1, hk⟩) := mul_pos hc_pos (hbj_pos ⟨k.1, hk⟩)
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        linarith
      · by_cases hk1 : k = k₁
        · subst hk1
          simp only [aT, hk, dite_false, ite_true]
          by_contra hne
          have hk0 : k₁ ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
          have h1 : (c • vstar) k₁ b₁ ≤ 0 := by
            have := hv_sgn k₁ b₁ (Ne.symm hne); simpa [k₀, hk0] using this
          have h2 : 0 < c * vstar k₁ b₁ := mul_pos hc_pos hb₁_gt
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          linarith
        · have hne1 : k.1 ≠ n - 2 := fun h => hk1 (Fin.ext h)
          have hk0 : k = k₀ := Fin.ext (by dsimp [k₀]; omega)
          subst hk0
          simp only [aT, hk, dite_false, hk1, ite_false]
          by_contra hne
          have h1 : 0 ≤ (c • vstar) k₀ b₀ := by
            have := hv_sgn k₀ b₀ (Ne.symm hne); simpa [k₀] using this
          have h2 : c * vstar k₀ b₀ < 0 := mul_neg_of_pos_of_neg hc_pos hb₀_lt
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          linarith
  -- Step 2: Sum of fiber cardinalities equals 3^(n - 2), which is odd!
  have hsum_card : ∑ a : Fin n → Fin 3,
      (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card =
      3 ^ (n - 2) := by
    have h1 : ∑ a : Fin n → Fin 3,
        (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card =
        ∑ T : Fin (n - 2) → Fin 3,
        (Finset.univ.filter (fun a : Fin n → Fin 3 => IsDoorRay hn x a T)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    have h2 : ∀ T : Fin (n - 2) → Fin 3,
        (Finset.univ.filter (fun a : Fin n → Fin 3 => IsDoorRay hn x a T)).card = 1 := by
      intro T
      obtain ⟨a, ha, huniq_a⟩ := huniq T
      have heq : Finset.univ.filter (fun a' : Fin n → Fin 3 => IsDoorRay hn x a' T) = {a} := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => huniq_a a' h, fun h => h ▸ ha⟩
      rw [heq, Finset.card_singleton]
    simp [h2]
  have hodd_sum : Odd (∑ a : Fin n → Fin 3,
      (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card) := by
    rw [hsum_card]
    exact Odd.pow (by decide : Odd 3)
  have hodd_exists : ∃ a : Fin n → Fin 3,
      Odd (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card := by
    by_contra hall
    push Not at hall
    have heven_sum : Even (∑ a : Fin n → Fin 3,
        (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card) := by
      have hmod : (∑ a : Fin n → Fin 3,
          (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card) % 2 = 0 := by
        rw [Finset.sum_nat_mod]
        have h0 : ∀ a ∈ (Finset.univ : Finset (Fin n → Fin 3)),
            (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card % 2 = 0 :=
          fun a _ => Nat.even_iff.mp (Nat.not_odd_iff_even.mp (hall a))
        rw [Finset.sum_eq_zero h0]; norm_num
      exact Nat.even_iff.mpr hmod
    exact (Nat.not_even_iff_odd.mpr hodd_sum) heven_sum
  obtain ⟨a, ha⟩ := hodd_exists
  refine ⟨a, ?_⟩
  have hnc : Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T} =
      (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext T; simp
  rwa [hnc]

/- ### Section 4: Finite bipartite parity handshaking on P(d) -/

/-- The unique third element of `Fin 3` distinct from two distinct elements `a` and `b`. -/
def thirdFin3 (a b : Fin 3) : Fin 3 :=
  if a = 0 then (if b = 1 then 2 else 1)
  else if a = 1 then (if b = 0 then 2 else 0)
  else (if b = 0 then 1 else 0)

lemma thirdFin3_ne_left {a b : Fin 3} (hab : a ≠ b) : thirdFin3 a b ≠ a := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma thirdFin3_ne_right {a b : Fin 3} (hab : a ≠ b) : thirdFin3 a b ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma fin3_eq_of_ne_ne {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    c = thirdFin3 a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hca | exact absurd rfl hcb | decide

/-- Signed difference vector `v p` relative to apex `a*` with `I_+ = {n - 1}` and
`I_- = {0, ..., n - 2}`. -/
def signedDiff {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ))
    (a : Fin n → Fin 3) (p : NonApexIdx n a) : Fin (n + 1) → ℝ :=
  if p.1.1 = ⟨n - 1, by omega⟩ then x p.1.1 p.1.2 - x p.1.1 (a p.1.1)
  else x p.1.1 (a p.1.1) - x p.1.1 p.1.2

/-- Sign `±1` of index `p` relative to `I_+ = {n - 1}`. -/
def idxSign {n : ℕ} (hn : 2 ≤ n) {a : Fin n → Fin 3} (p : NonApexIdx n a) : ℝ :=
  if p.1.1 = ⟨n - 1, by omega⟩ then 1 else -1

lemma signedDiff_eq_smul {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ))
    (a : Fin n → Fin 3) (p : NonApexIdx n a) :
    signedDiff hn x a p = idxSign hn p • (x p.1.1 p.1.2 - x p.1.1 (a p.1.1)) := by
  unfold signedDiff idxSign
  split_ifs
  · simp
  · ext r; simp

lemma idxSign_mul_self {n : ℕ} (hn : 2 ≤ n) {a : Fin n → Fin 3} (p : NonApexIdx n a) :
    idxSign hn p * idxSign hn p = 1 := by
  unfold idxSign; split_ifs <;> norm_num

lemma idxSign_ne_zero {n : ℕ} (hn : 2 ≤ n) {a : Fin n → Fin 3} (p : NonApexIdx n a) :
    idxSign hn p ≠ 0 := by
  unfold idxSign; split_ifs <;> norm_num

/-- Main bipartite parity handshaking theorem for `n ≥ 2`:
Given a generic grid `x`, an apex `a*` with an odd number of door rays, and a vector `d`
avoiding all `n`-column spans of `signedDiff hn x a*`, there exists a non-negative solution
`β : NonApexIdx n a* → ℝ` of `∑ p, β p • signedDiff hn x a* p = d` whose zero set either
contains an element with coordinate `n - 1` OR contains an element from every coordinate `< n - 1`. -/
lemma exists_winning_conic_repr {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)} (hgen : IsGenericGrid x)
    (a : Fin n → Fin 3)
    (hodd_rays : Odd (Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T}))
    (d : Fin (n + 1) → ℝ)
    (hd_gen : ∀ (f : Fin n → NonApexIdx n a), Function.Injective f →
      (Matrix.of (fun r (j : Fin (n + 1)) =>
        if h : j.1 < n then signedDiff hn x a (f ⟨j.1, h⟩) r else d r)).det ≠ 0) :
    ∃ β : NonApexIdx n a → ℝ,
      (∀ p, 0 ≤ β p) ∧
      (∑ p : NonApexIdx n a, β p • signedDiff hn x a p = d) ∧
      ((∃ p : NonApexIdx n a, p.1.1 = ⟨n - 1, by omega⟩ ∧ β p = 0) ∨
       (∀ k : Fin n, k ≠ ⟨n - 1, by omega⟩ → ∃ p : NonApexIdx n a, p.1.1 = k ∧ β p = 0)) := by
  classical
  let Idx := NonApexIdx n a
  let W := gridKernel x
  let k₀ : Fin n := ⟨n - 1, by omega⟩
  let k₁ : Fin n := ⟨n - 2, by omega⟩
  have h2n : Fintype.card Idx = 2 * n := card_nonApexIdx a
  have hW_dim : Module.finrank ℝ W = n - 1 := finrank_gridKernel (by omega) hgen
  -- Linear functionals g p : W →ₗ[ℝ] ℝ
  let g : Idx → (W →ₗ[ℝ] ℝ) := fun p =>
    { toFun := fun r => idxSign hn p * r.1 p.1.1 p.1.2
      map_add' := fun r₁ r₂ => by simp [mul_add]
      map_smul' := fun c r => by simp [smul_eq_mul]; ring }
  have hg_sum : ∀ r : W, ∑ p : Idx, g p r • signedDiff hn x a p = 0 := by
    intro r
    have h1 : ∑ p : Idx, g p r • signedDiff hn x a p =
        ∑ p : Idx, r.1 p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a p.1.1)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [signedDiff_eq_smul, smul_smul]
      change (idxSign hn p * r.1 p.1.1 p.1.2 * idxSign hn p) • _ = _
      have hm : idxSign hn p * r.1 p.1.1 p.1.2 * idxSign hn p = r.1 p.1.1 p.1.2 := by
        calc idxSign hn p * r.1 p.1.1 p.1.2 * idxSign hn p
            = (idxSign hn p * idxSign hn p) * r.1 p.1.1 p.1.2 := by ring
          _ = r.1 p.1.1 p.1.2 := by rw [idxSign_mul_self, one_mul]
      rw [hm]
    rw [h1, ← sum_grid_eq_apex_diff r.2.1 a, r.2.2]
  -- Particular solution α₀ : Idx → ℝ of ∑ p, α₀ p • signedDiff hn x a p = d
  have hex_α₀ : ∃ α₀ : Idx → ℝ, ∑ p : Idx, α₀ p • signedDiff hn x a p = d := by
    have hle : n + 1 ≤ Fintype.card Idx := by rw [h2n]; omega
    obtain ⟨S', _, hS'card⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset Idx)) (by simp) hle
    let eqv : Fin (n + 1) ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'card])).symm
    let cols : Fin (n + 1) → Idx := fun j => (eqv j).1
    have hinj : Function.Injective cols := fun j₁ j₂ h => eqv.injective (Subtype.ext h)
    have hdet : (subDiffMatrix x a cols).det ≠ 0 := hgen a cols hinj
    let c : Fin (n + 1) → ℝ := (subDiffMatrix x a cols)⁻¹.mulVec d
    let α₀ : Idx → ℝ := fun p => if hp : p ∈ S' then idxSign hn p * c (eqv.symm ⟨p, hp⟩) else 0
    refine ⟨α₀, ?_⟩
    ext r
    have hmul : (subDiffMatrix x a cols).mulVec c = d := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [← congrFun hmul r]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, subDiffMatrix]
    have hrew : ∑ p : Idx, α₀ p * signedDiff hn x a p r =
        ∑ p ∈ S'.attach, c (eqv.symm p) * (x p.1.1.1 p.1.1.2 r - x p.1.1.1 (a p.1.1.1) r) := by
      have h1 : ∑ p : Idx, α₀ p * signedDiff hn x a p r =
          ∑ p ∈ S', α₀ p * signedDiff hn x a p r :=
        (Finset.sum_subset (Finset.subset_univ S')
          (f := fun p : Idx => α₀ p * signedDiff hn x a p r)
          (fun p _ hp => by simp [α₀, hp])).symm
      rw [h1, ← Finset.sum_attach S']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [signedDiff_eq_smul]
      simp only [α₀, p.2, dite_true, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc idxSign hn p.1 * c (eqv.symm p) * (idxSign hn p.1 * (x p.1.1.1 p.1.1.2 r - x p.1.1.1 (a p.1.1.1) r))
          = (idxSign hn p.1 * idxSign hn p.1) * (c (eqv.symm p) * (x p.1.1.1 p.1.1.2 r - x p.1.1.1 (a p.1.1.1) r)) := by ring
        _ = c (eqv.symm p) * (x p.1.1.1 p.1.1.2 r - x p.1.1.1 (a p.1.1.1) r) := by rw [idxSign_mul_self, one_mul]
    rw [hrew, ← Finset.univ_eq_attach]
    refine Fintype.sum_equiv eqv.symm _ _ fun p => ?_
    dsimp only [cols]
    simp only [Equiv.apply_symm_apply]
    ring
  obtain ⟨α₀, hα₀⟩ := hex_α₀
  let h : Idx → W → ℝ := fun p r => α₀ p + g p r
  have hh_sum : ∀ r : W, ∑ p : Idx, h p r • signedDiff hn x a p = d := by
    intro r
    simp only [h, add_smul, Finset.sum_add_distrib, hα₀, hg_sum, add_zero]
  -- Key Lemma A: for every B of card n - 1, evalB : W →ₗ[ℝ] (B → ℝ) is bijective!
  have hevalB_bij : ∀ B : Finset Idx, B.card = n - 1 →
      Function.Bijective (fun r : W => fun p : B => g p.1 r) := by
    intro B hB
    let L : W →ₗ[ℝ] (B → ℝ) :=
      { toFun := fun r p => g p.1 r
        map_add' := fun r₁ r₂ => by ext p; exact (g p.1).map_add r₁ r₂
        map_smul' := fun c r => by ext p; exact (g p.1).map_smul c r }
    have hker : LinearMap.ker L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro r hr
      have hzero_B : ∀ p ∈ B, r.1 p.1.1 p.1.2 = 0 := by
        intro p hp
        have hgp : g p r = 0 := congrFun (LinearMap.mem_ker.mp hr) ⟨p, hp⟩
        change idxSign hn p * r.1 p.1.1 p.1.2 = 0 at hgp
        exact (mul_eq_zero.mp hgp).resolve_left (idxSign_ne_zero hn p)
      have hBc : Bᶜ.card ≤ n + 1 := by
        rw [Finset.card_compl, h2n, hB]; omega
      have hr0 := eq_zero_of_support_le hgen r.2 a Bᶜ hBc
        (fun p hp => hzero_B p (by simpa using hp))
      exact Subtype.ext hr0
    have hdim : Module.finrank ℝ W = Module.finrank ℝ (B → ℝ) := by
      rw [hW_dim, Module.finrank_pi, Fintype.card_coe, hB]
    have hsurj : LinearMap.range L = ⊤ :=
      (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker
    exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hsurj⟩
  -- Key Lemma B: no r : W can have ≥ n zeros of h!
  have hnot_n_zeros : ∀ r : W, (Finset.univ.filter (fun p : Idx => h p r = 0)).card < n := by
    intro r
    by_contra hge
    push Not at hge
    obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hge
    let Z₀c : Finset Idx := Z₀ᶜ
    have hZ₀c_card : Z₀c.card = n := by
      dsimp [Z₀c]; rw [Finset.card_compl, h2n, hZ₀_card]; omega
    let eqv : Fin n ≃ Z₀c := (Fintype.equivFinOfCardEq (by simp [hZ₀c_card])).symm
    let f : Fin n → Idx := fun j => (eqv j).1
    have hinj : Function.Injective f := fun j₁ j₂ h => eqv.injective (Subtype.ext h)
    have hdet : (Matrix.of (fun r' (j : Fin (n + 1)) =>
        if hj : j.1 < n then signedDiff hn x a (f ⟨j.1, hj⟩) r' else d r')).det ≠ 0 :=
      hd_gen f hinj
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (fun r' (j : Fin (n + 1)) =>
      if hj : j.1 < n then signedDiff hn x a (f ⟨j.1, hj⟩) r' else d r')
    let w : Fin (n + 1) → ℝ := fun j =>
      if hj : j.1 < n then h (f ⟨j.1, hj⟩) r else -1
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hlast := congrFun hw0 ⟨n, Nat.lt_succ_self n⟩
      simp [w] at hlast
    have hMw : M.mulVec w = 0 := by
      ext r'
      simp only [Matrix.mulVec, dotProduct, M, w, Matrix.of_apply, Pi.zero_apply]
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last n).1 < n := by simp
      simp only [hlast, dite_false]
      have hsum_n : ∑ j : Fin n,
          (if hj : (j.castSucc).1 < n then signedDiff hn x a (f ⟨(j.castSucc).1, hj⟩) r' else d r') *
          (if hj : (j.castSucc).1 < n then h (f ⟨(j.castSucc).1, hj⟩) r else -1) =
          ∑ p ∈ Z₀c, h p r * signedDiff hn x a p r' := by
        have h1 : ∑ j : Fin n,
            (if hj : (j.castSucc).1 < n then signedDiff hn x a (f ⟨(j.castSucc).1, hj⟩) r' else d r') *
            (if hj : (j.castSucc).1 < n then h (f ⟨(j.castSucc).1, hj⟩) r else -1) =
            ∑ j : Fin n, h (f j) r * signedDiff hn x a (f j) r' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_castSucc, j.2, dite_true, Fin.eta]
          ring
        rw [h1, ← Finset.sum_attach Z₀c, ← Finset.univ_eq_attach]
        exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      rw [hsum_n]
      have hd_eq : ∑ p ∈ Z₀c, h p r * signedDiff hn x a p r' = d r' := by
        have hfull : ∑ p : Idx, h p r * signedDiff hn x a p r' = d r' := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hh_sum r) r'
        rw [← hfull]
        exact Finset.sum_subset (Finset.subset_univ Z₀c) fun p _ hp => by
          have hpZ : p ∈ Z₀ := by simpa [Z₀c] using hp
          have hp0 : h p r = 0 := (Finset.mem_filter.mp (hZ₀_sub hpZ)).2
          rw [hp0, zero_mul]
      rw [hd_eq]
      ring
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec w := (Matrix.one_mulVec w).symm
        _ = (M⁻¹ * M).mulVec w := by rw [hinv]
        _ = M⁻¹.mulVec (M.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMw, Matrix.mulVec_zero]
    exact hw_ne hw0
  -- Define Verts and Doors
  let Verts : Finset (Finset Idx) := Finset.univ.filter fun B =>
    B.card = n - 1 ∧ ∃ r : W, (∀ p ∈ B, h p r = 0) ∧ (∀ q ∉ B, 0 < h q r)
  let doorSet (T : Fin (n - 2) → Fin 3) (hT : ∀ j : Fin (n - 2), T j ≠ a ⟨j.1, by omega⟩) :
      Finset Idx :=
    Finset.univ.image fun j : Fin (n - 2) => ⟨(⟨j.1, by omega⟩, T j), hT j⟩
  have hdoorSet_card : ∀ (T : Fin (n - 2) → Fin 3) (hT : ∀ j, T j ≠ a ⟨j.1, by omega⟩),
      (doorSet T hT).card = n - 2 := by
    intro T hT
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq => by
      have := congrArg (fun p : Idx => p.1.1.1) heq
      exact Fin.ext this), Finset.card_fin]
  -- Valid door tuples
  let ValidT : Finset (Fin (n - 2) → Fin 3) :=
    Finset.univ.filter fun T => ∀ j : Fin (n - 2), T j ≠ a ⟨j.1, by omega⟩
  -- Key Lemma C: For every T ∈ ValidT, Odd #{B ∈ Verts | doorSet T ⊆ B} ↔ IsDoorRay hn x a T!
  have hcol_parity : ∀ (T : Fin (n - 2) → Fin 3) (hT : ∀ j, T j ≠ a ⟨j.1, by omega⟩),
      Odd (Verts.filter (fun B => doorSet T hT ⊆ B)).card ↔ IsDoorRay hn x a T := by
    intro T hT
    let D : Finset Idx := doorSet T hT
    have hD_card : D.card = n - 2 := hdoorSet_card T hT
    -- Pick any q₀ ∉ D to extend D to size n - 1
    have hDc_card : Dᶜ.card = n + 2 := by rw [Finset.card_compl, h2n, hD_card]; omega
    obtain ⟨q₀, hq₀c⟩ := (Finset.card_pos.mp (by omega) : Dᶜ.Nonempty)
    have hDc_ne : Dᶜ.Nonempty := ⟨q₀, hq₀c⟩
    have hq₀ : q₀ ∉ D := Finset.mem_compl.mp hq₀c
    let B₀ : Finset Idx := insert q₀ D
    have hB₀_card : B₀.card = n - 1 := by rw [Finset.card_insert_of_notMem hq₀, hD_card]; omega
    obtain ⟨hinjB₀, hsurjB₀⟩ := hevalB_bij B₀ hB₀_card
    -- Base point r₀ ∈ W with h p r₀ = 0 for all p ∈ D (and g q₀ r₀ = 0)
    obtain ⟨r₀, hr₀_eq⟩ := hsurjB₀ (fun p => -α₀ p.1)
    have hr₀_D : ∀ p ∈ D, h p r₀ = 0 := fun p hp => by
      have := congrFun hr₀_eq ⟨p, Finset.mem_insert_of_mem hp⟩
      dsimp [h]; linarith
    -- Direction uD ∈ W with g p uD = 0 for all p ∈ D and g q₀ uD = 1
    obtain ⟨uD, huD_eq⟩ := hsurjB₀ (fun p => if p.1 = q₀ then 1 else 0)
    have huD_D : ∀ p ∈ D, g p uD = 0 := fun p hp => by
      have hne : p ≠ q₀ := fun heq => hq₀ (heq ▸ hp)
      have := congrFun huD_eq ⟨p, Finset.mem_insert_of_mem hp⟩
      simpa [hne] using this
    have huD_q0 : g q₀ uD = 1 := by
      have := congrFun huD_eq ⟨q₀, Finset.mem_insert_self _ _⟩
      simpa using this
    have huD_ne : uD ≠ 0 := fun h0 => by rw [h0, map_zero] at huD_q0; norm_num at huD_q0
    -- For every q ∉ D, g q uD ≠ 0!
    have huD_nz : ∀ q : Idx, q ∉ D → g q uD ≠ 0 := by
      intro q hq hgq0
      have hcard' : (insert q D).card = n - 1 := by rw [Finset.card_insert_of_notMem hq, hD_card]; omega
      have hinj' := (hevalB_bij (insert q D) hcard').1
      have h0 : uD = 0 := hinj' (by
        ext ⟨p, hp⟩
        rcases Finset.mem_insert.mp hp with rfl | hpD
        · simp [hgq0]
        · simp [huD_D p hpD])
      exact huD_ne h0
    -- Any r ∈ W with ∀ p ∈ D, h p r = 0 equals r₀ + t • uD for t = g q₀ (r - r₀)!
    have hline : ∀ r : W, (∀ p ∈ D, h p r = 0) → ∃ t : ℝ, r = r₀ + t • uD := by
      intro r hrD
      let t : ℝ := g q₀ (r - r₀)
      refine ⟨t, ?_⟩
      have hdiff0 : r - (r₀ + t • uD) = 0 := hinjB₀ (by
        ext ⟨p, hp⟩
        simp only [map_sub, map_add, map_smul, smul_eq_mul, map_zero]
        rcases Finset.mem_insert.mp hp with rfl | hpD
        · simp [t, huD_q0]
        · have h1 := hrD p hpD
          have h2 := hr₀_D p hpD
          have h3 := huD_D p hpD
          dsimp [h] at h1 h2
          rw [h3, mul_zero, add_zero]
          linarith)
      exact sub_eq_zero.mp hdiff0
    -- Crossing time tq q = - h q r₀ / g q uD for q ∉ D
    let tq : Idx → ℝ := fun q => -h q r₀ / g q uD
    have hh_line : ∀ (q : Idx), q ∉ D → ∀ t : ℝ,
        h q (r₀ + t • uD) = g q uD * (t - tq q) := by
      intro q hq t
      have hnz := huD_nz q hq
      simp only [h, map_add, map_smul, smul_eq_mul, tq]
      field_simp [hnz]
      ring
    -- Crossing times are pairwise distinct on Dᶜ
    have htq_inj : ∀ q₁ ∈ Dᶜ, ∀ q₂ ∈ Dᶜ, tq q₁ = tq q₂ → q₁ = q₂ := by
      intro q₁ hq₁ q₂ hq₂ heq
      by_contra hne
      have hq₁' : q₁ ∉ D := Finset.mem_compl.mp hq₁
      have hq₂' : q₂ ∉ D := Finset.mem_compl.mp hq₂
      let r1 : W := r₀ + tq q₁ • uD
      let Z : Finset Idx := insert q₁ (insert q₂ D)
      have hZ_sub : Z ⊆ Finset.univ.filter (fun p : Idx => h p r1 = 0) := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hp with hpq1 | hp'
        · rw [hpq1, hh_line q₁ hq₁']; ring
        · rcases Finset.mem_insert.mp hp' with hpq2 | hpD
          · rw [hpq2, hh_line q₂ hq₂', heq]; ring
          · simp only [h, r1, map_add, map_smul, smul_eq_mul, huD_D p hpD, mul_zero, add_zero]
            exact hr₀_D p hpD
      have hZ_card : Z.card = n := by
        have hq1_not : q₁ ∉ insert q₂ D := fun hmem => by
          rcases Finset.mem_insert.mp hmem with h12 | hD
          · exact hne h12
          · exact hq₁' hD
        rw [Finset.card_insert_of_notMem hq1_not, Finset.card_insert_of_notMem hq₂', hD_card]
        omega
      have hlt := hnot_n_zeros r1
      have hle := Finset.card_le_card hZ_sub
      omega
    -- Partition Dᶜ into Spos and Sneg
    let Spos : Finset Idx := Dᶜ.filter fun q => 0 < g q uD
    let Sneg : Finset Idx := Dᶜ.filter fun q => g q uD < 0
    have hmem_Spos_or_Sneg : ∀ q ∈ Dᶜ, q ∈ Spos ∨ q ∈ Sneg := by
      intro q hq
      rcases lt_or_gt_of_ne (huD_nz q (Finset.mem_compl.mp hq)) with hlt | hgt
      · right; exact Finset.mem_filter.mpr ⟨hq, hlt⟩
      · left; exact Finset.mem_filter.mpr ⟨hq, hgt⟩
    -- Exact characterization of B ∈ Verts with D ⊆ B: B = insert q D for q ∈ GoodQ
    let GoodQ : Finset Idx := Dᶜ.filter fun q =>
      (∀ q' ∈ Spos, tq q' ≤ tq q) ∧ (∀ q' ∈ Sneg, tq q ≤ tq q')
    have hcard_eq_GoodQ : (Verts.filter (fun B => D ⊆ B)).card = GoodQ.card := by
      symm
      refine Finset.card_bij (fun q _ => insert q D) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hqc, hpos, hneg⟩ := Finset.mem_filter.mp hq
        have hqD : q ∉ D := Finset.mem_compl.mp hqc
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.subset_insert q D⟩
        · rw [Finset.card_insert_of_notMem hqD, hD_card]; omega
        · refine ⟨r₀ + tq q • uD, ?_, ?_⟩
          · intro p hp
            rcases Finset.mem_insert.mp hp with hpq | hpD
            · rw [hpq, hh_line q hqD]; ring
            · simp only [h, map_add, map_smul, smul_eq_mul, huD_D p hpD, mul_zero, add_zero]
              exact hr₀_D p hpD
          · intro q' hq'
            have hq'ne : q' ≠ q := fun heq => hq' (heq ▸ Finset.mem_insert_self q D)
            have hq'D : q' ∉ D := fun hpD => hq' (Finset.mem_insert_of_mem hpD)
            have hq'c : q' ∈ Dᶜ := Finset.mem_compl.mpr hq'D
            have htne : tq q' ≠ tq q := fun heq => hq'ne (htq_inj q' hq'c q hqc heq)
            rw [hh_line q' hq'D]
            rcases hmem_Spos_or_Sneg q' hq'c with hsp | hsn
            · have hgpos : 0 < g q' uD := (Finset.mem_filter.mp hsp).2
              have hle : tq q' ≤ tq q := hpos q' hsp
              have hlt : tq q' < tq q := lt_of_le_of_ne hle htne
              exact mul_pos hgpos (sub_pos.mpr hlt)
            · have hgneg : g q' uD < 0 := (Finset.mem_filter.mp hsn).2
              have hle : tq q ≤ tq q' := hneg q' hsn
              have hlt : tq q < tq q' := lt_of_le_of_ne hle htne.symm
              exact mul_pos_of_neg_of_neg hgneg (sub_neg.mpr hlt)
      · intro q₁ hq₁ q₂ hq₂ heq
        have hq₁D : q₁ ∉ D := Finset.mem_compl.mp (Finset.mem_filter.mp hq₁).1
        have hmem : q₁ ∈ insert q₂ D := heq ▸ Finset.mem_insert_self q₁ D
        rcases Finset.mem_insert.mp hmem with rfl | hD
        · rfl
        · exact absurd hD hq₁D
      · intro B hB
        obtain ⟨hBV, hDsub⟩ := Finset.mem_filter.mp hB
        obtain ⟨_, hBcard, r, hr0, hrpos⟩ := Finset.mem_filter.mp hBV
        have hsdiff_card : (B \ D).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hDsub; omega
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        have hq_sdiff : q ∈ B \ D := hq_eq ▸ Finset.mem_singleton_self q
        obtain ⟨hqB, hqD⟩ := Finset.mem_sdiff.mp hq_sdiff
        have hBins : insert q D = B := by
          ext p
          by_cases hpD : p ∈ D
          · simp [hpD, hDsub hpD]
          · constructor
            · intro hp
              rcases Finset.mem_insert.mp hp with rfl | hpD'
              · exact hqB
              · exact absurd hpD' hpD
            · intro hpB
              have hp_sd : p ∈ B \ D := Finset.mem_sdiff.mpr ⟨hpB, hpD⟩
              rw [hq_eq, Finset.mem_singleton] at hp_sd
              exact hp_sd ▸ Finset.mem_insert_self q D
        obtain ⟨t, rfl⟩ := hline r (fun p hp => hr0 p (hDsub hp))
        have ht_eq : t = tq q := by
          have h0 : h q (r₀ + t • uD) = 0 := hr0 q hqB
          rw [hh_line q hqD] at h0
          have hsub0 : t - tq q = 0 := (mul_eq_zero.mp h0).resolve_left (huD_nz q hqD)
          linarith
        subst ht_eq
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hqD, ?_, ?_⟩, hBins⟩
        · intro q' hq'
          by_cases heq : q' = q
          · rw [heq]
          · have hq'D : q' ∉ D := Finset.mem_compl.mp (Finset.mem_filter.mp hq').1
            have hq'B : q' ∉ B := by
              rw [← hBins]; intro hmem
              rcases Finset.mem_insert.mp hmem with rfl | hD
              · exact heq rfl
              · exact hq'D hD
            have hpos' : 0 < h q' (r₀ + tq q • uD) := hrpos q' hq'B
            rw [hh_line q' hq'D] at hpos'
            have hgpos : 0 < g q' uD := (Finset.mem_filter.mp hq').2
            have hsub : 0 < tq q - tq q' := pos_of_mul_pos_right hpos' (le_of_lt hgpos)
            linarith
        · intro q' hq'
          by_cases heq : q' = q
          · rw [heq]
          · have hq'D : q' ∉ D := Finset.mem_compl.mp (Finset.mem_filter.mp hq').1
            have hq'B : q' ∉ B := by
              rw [← hBins]; intro hmem
              rcases Finset.mem_insert.mp hmem with rfl | hD
              · exact heq rfl
              · exact hq'D hD
            have hpos' : 0 < h q' (r₀ + tq q • uD) := hrpos q' hq'B
            rw [hh_line q' hq'D] at hpos'
            have hgneg : g q' uD < 0 := (Finset.mem_filter.mp hq').2
            have hsub : tq q - tq q' < 0 := by
              by_contra hge
              push Not at hge
              have : g q' uD * (tq q - tq q') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hgneg) hge
              linarith
            linarith
    -- Parity of GoodQ.card: Odd GoodQ.card ↔ Spos = ∅ ∨ Sneg = ∅
    have hGoodQ_odd : Odd GoodQ.card ↔ Spos = ∅ ∨ Sneg = ∅ := by
      by_cases hSp : Spos = ∅
      · have hSn_eq : Sneg = Dᶜ := by
          ext q
          constructor
          · intro hq; exact (Finset.mem_filter.mp hq).1
          · intro hq
            rcases hmem_Spos_or_Sneg q hq with h1 | h2
            · simp [hSp] at h1
            · exact h2
        obtain ⟨q_min, hq_min_mem, hq_min_le⟩ := Finset.exists_min_image Dᶜ tq hDc_ne
        have hGoodQ_eq : GoodQ = {q_min} := by
          ext q
          simp only [GoodQ, Finset.mem_filter, Finset.mem_singleton, hSp, Finset.notMem_empty,
            IsEmpty.forall_iff, implies_true, true_and, hSn_eq]
          constructor
          · rintro ⟨hqc, hle⟩
            have heq : tq q = tq q_min := le_antisymm (hle q_min hq_min_mem) (hq_min_le q hqc)
            exact htq_inj q hqc q_min hq_min_mem heq
          · rintro rfl
            exact ⟨hq_min_mem, hq_min_le⟩
        rw [hGoodQ_eq, Finset.card_singleton]
        exact ⟨fun _ => Or.inl hSp, fun _ => odd_one⟩
      · by_cases hSn : Sneg = ∅
        · have hSp_eq : Spos = Dᶜ := by
            ext q
            constructor
            · intro hq; exact (Finset.mem_filter.mp hq).1
            · intro hq
              rcases hmem_Spos_or_Sneg q hq with h1 | h2
              · exact h1
              · simp [hSn] at h2
          obtain ⟨q_max, hq_max_mem, hq_max_ge⟩ := Finset.exists_max_image Dᶜ tq hDc_ne
          have hGoodQ_eq : GoodQ = {q_max} := by
            ext q
            simp only [GoodQ, Finset.mem_filter, Finset.mem_singleton, hSn, Finset.notMem_empty,
              IsEmpty.forall_iff, implies_true, and_true, hSp_eq]
            constructor
            · rintro ⟨hqc, hge⟩
              have heq : tq q = tq q_max := le_antisymm (hq_max_ge q hqc) (hge q_max hq_max_mem)
              exact htq_inj q hqc q_max hq_max_mem heq
            · rintro rfl
              exact ⟨hq_max_mem, hq_max_ge⟩
          rw [hGoodQ_eq, Finset.card_singleton]
          exact ⟨fun _ => Or.inr hSn, fun _ => odd_one⟩
        · have hSp_ne : Spos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSp
          have hSn_ne : Sneg.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSn
          obtain ⟨q_p, hqp_mem, hqp_max⟩ := Finset.exists_max_image Spos tq hSp_ne
          obtain ⟨q_n, hqn_mem, hqn_min⟩ := Finset.exists_min_image Sneg tq hSn_ne
          have hqp_c : q_p ∈ Dᶜ := (Finset.mem_filter.mp hqp_mem).1
          have hqn_c : q_n ∈ Dᶜ := (Finset.mem_filter.mp hqn_mem).1
          have hqp_ne_qn : q_p ≠ q_n := by
            intro heq
            have h1 : 0 < g q_p uD := (Finset.mem_filter.mp hqp_mem).2
            have h2 : g q_p uD < 0 := heq ▸ (Finset.mem_filter.mp hqn_mem).2
            linarith
          have htne : tq q_p ≠ tq q_n := fun heq => hqp_ne_qn (htq_inj q_p hqp_c q_n hqn_c heq)
          have hnot_odd : ¬ Odd GoodQ.card := by
            rcases lt_or_gt_of_ne htne with hlt | hgt
            · have hGoodQ_eq : GoodQ = {q_p, q_n} := by
                ext q
                simp only [GoodQ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hqc, hpos, hneg⟩
                  rcases hmem_Spos_or_Sneg q hqc with hsp | hsn
                  · left
                    have heq : tq q = tq q_p := le_antisymm (hqp_max q hsp) (hpos q_p hqp_mem)
                    exact htq_inj q hqc q_p hqp_c heq
                  · right
                    have heq : tq q = tq q_n := le_antisymm (hneg q_n hqn_mem) (hqn_min q hsn)
                    exact htq_inj q hqc q_n hqn_c heq
                · rintro (rfl | rfl)
                  · exact ⟨hqp_c, hqp_max, fun q' hq' => le_trans (le_of_lt hlt) (hqn_min q' hq')⟩
                  · exact ⟨hqn_c, fun q' hq' => le_trans (hqp_max q' hq') (le_of_lt hlt), hqn_min⟩
              rw [hGoodQ_eq, Finset.card_pair hqp_ne_qn]
              decide
            · have hGoodQ_eq : GoodQ = ∅ := by
                ext q
                simp only [GoodQ, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, hpos, hneg⟩
                have h1 := hpos q_p hqp_mem
                have h2 := hneg q_n hqn_mem
                linarith
              rw [hGoodQ_eq, Finset.card_empty]
              decide
          exact ⟨fun hodd => absurd hodd hnot_odd,
            fun hor => hor.elim (fun h => absurd h hSp) (fun h => absurd h hSn)⟩
    -- Connect Spos = ∅ ∨ Sneg = ∅ to IsDoorRay hn x a T
    have hS_iff_door : (Spos = ∅ ∨ Sneg = ∅) ↔ IsDoorRay hn x a T := by
      constructor
      · intro hor
        refine ⟨hT, ?_⟩
        rcases hor with hSp | hSn
        · refine ⟨(-uD).1, (-uD).2, ?_, ?_, ?_⟩
          · intro h0
            apply huD_ne
            apply Subtype.ext
            have : -(uD.1) = 0 := h0
            exact neg_eq_zero.mp this
          · intro j
            let p : Idx := ⟨(⟨j.1, by omega⟩, T j), hT j⟩
            have hpD : p ∈ D := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            have hg0 : g p uD = 0 := huD_D p hpD
            have hu0 : uD.1 ⟨j.1, by omega⟩ (T j) = 0 :=
              (mul_eq_zero.mp hg0).resolve_left (idxSign_ne_zero hn p)
            change -uD.1 ⟨j.1, by omega⟩ (T j) = 0
            linarith
          · intro k b hb
            let p : Idx := ⟨(k, b), hb⟩
            have hgle : g p uD ≤ 0 := by
              by_cases hpD : p ∈ D
              · rw [huD_D p hpD]
              · by_contra hgt
                push Not at hgt
                have hmem : p ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hpD, hgt⟩
                simp [hSp] at hmem
            change idxSign hn p * uD.1 k b ≤ 0 at hgle
            change if k = k₀ then 0 ≤ -uD.1 k b else -uD.1 k b ≤ 0
            unfold idxSign at hgle
            dsimp only [p, k₀] at hgle ⊢
            split_ifs with hk
            · simp only [hk, ite_true, one_mul] at hgle; rw [hk]; linarith
            · simp only [hk, ite_false, neg_mul, one_mul] at hgle; linarith
        · refine ⟨uD.1, uD.2, fun h0 => huD_ne (Subtype.ext h0), ?_, ?_⟩
          · intro j
            let p : Idx := ⟨(⟨j.1, by omega⟩, T j), hT j⟩
            have hpD : p ∈ D := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            have hg0 : g p uD = 0 := huD_D p hpD
            exact (mul_eq_zero.mp hg0).resolve_left (idxSign_ne_zero hn p)
          · intro k b hb
            let p : Idx := ⟨(k, b), hb⟩
            have hgge : 0 ≤ g p uD := by
              by_cases hpD : p ∈ D
              · rw [huD_D p hpD]
              · by_contra hlt
                push Not at hlt
                have hmem : p ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hpD, hlt⟩
                simp [hSn] at hmem
            change 0 ≤ idxSign hn p * uD.1 k b at hgge
            unfold idxSign at hgge
            dsimp only [p] at hgge
            split_ifs with hk
            · simp only [hk, ite_true, one_mul] at hgge; rw [hk]; exact hgge
            · simp only [hk, ite_false, neg_mul, one_mul] at hgge; linarith
      · rintro ⟨_, v, hv_mem, hv_ne, hv_T, hv_sign⟩
        let w : W := ⟨v, hv_mem⟩
        have hw_ne : w ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val h0)
        have hw_D : ∀ p ∈ D, g p w = 0 := by
          intro p hp
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
          change idxSign hn _ * v ⟨j.1, by omega⟩ (T j) = 0
          rw [hv_T j, mul_zero]
        let c : ℝ := g q₀ w
        have hw_eq : w = c • uD := by
          have hdiff : w - c • uD = 0 := hinjB₀ (by
            ext ⟨p, hp⟩
            simp only [map_sub, map_smul, smul_eq_mul, map_zero]
            rcases Finset.mem_insert.mp hp with rfl | hpD
            · simp [c, huD_q0]
            · rw [hw_D p hpD, huD_D p hpD]; ring)
          exact sub_eq_zero.mp hdiff
        have hc_ne : c ≠ 0 := by
          intro hc0
          apply hw_ne
          rw [hw_eq, hc0, zero_smul]
        have hgw_nn : ∀ p : Idx, 0 ≤ g p w := by
          intro p
          have hs := hv_sign p.1.1 p.1.2 p.2
          change 0 ≤ idxSign hn p * v p.1.1 p.1.2
          unfold idxSign
          split_ifs with hk
          · simp only [hk, ite_true] at hs; rw [hk]; linarith
          · simp only [hk, ite_false] at hs; linarith
        rcases lt_or_gt_of_ne hc_ne with hcn | hcp
        · left
          ext q
          simp only [Spos, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
          intro _
          have hnn := hgw_nn q
          rw [hw_eq, map_smul, smul_eq_mul] at hnn
          by_contra hgt
          push Not at hgt
          have : c * g q uD < 0 := mul_neg_of_neg_of_pos hcn hgt
          linarith
        · right
          ext q
          simp only [Sneg, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
          intro _
          have hnn := hgw_nn q
          rw [hw_eq, map_smul, smul_eq_mul] at hnn
          by_contra hlt
          push Not at hlt
          have : c * g q uD < 0 := mul_neg_of_pos_of_neg hcp hlt
          linarith
    rw [hcard_eq_GoodQ, hGoodQ_odd, hS_iff_door]
  -- Double counting over (B ∈ Verts, t ∈ ValidT.attach)
  let doorOf (t : ValidT) : Finset Idx := doorSet t.1 (Finset.mem_filter.mp t.2).2
  have hdouble :
      ∑ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card =
      ∑ t ∈ ValidT.attach, (Verts.filter (fun B => doorOf t ⊆ B)).card := by
    calc ∑ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card
        = ∑ B ∈ Verts, ∑ t ∈ ValidT.attach, if doorOf t ⊆ B then 1 else 0 := by
            refine Finset.sum_congr rfl fun B _ => by simp [Finset.card_filter]
      _ = ∑ t ∈ ValidT.attach, ∑ B ∈ Verts, if doorOf t ⊆ B then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ ValidT.attach, (Verts.filter (fun B => doorOf t ⊆ B)).card := by
            refine Finset.sum_congr rfl fun t _ => by simp [Finset.card_filter]
  have hrhs_odd : Odd (∑ t ∈ ValidT.attach, (Verts.filter (fun B => doorOf t ⊆ B)).card) := by
    rw [Nat.odd_iff]
    have hmod_eq :
        (∑ t ∈ ValidT.attach, (Verts.filter (fun B => doorOf t ⊆ B)).card) % 2 =
        (∑ t ∈ ValidT.attach, if IsDoorRay hn x a t.1 then 1 else 0) % 2 := by
      rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have hpar := hcol_parity t.1 (Finset.mem_filter.mp t.2).2
      by_cases hd : IsDoorRay hn x a t.1
      · have hodd := hpar.mpr hd
        dsimp only [doorOf]
        rw [if_pos hd, Nat.odd_iff.mp hodd]
      · have hnot : ¬ Odd (Verts.filter (fun B => doorOf t ⊆ B)).card := fun ho => hd (hpar.mp ho)
        have h0 : (Verts.filter (fun B => doorOf t ⊆ B)).card % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (Verts.filter (fun B => doorOf t ⊆ B)).card with h0 | h1
          · exact h0
          · exact absurd (Nat.odd_iff.mpr h1) hnot
        rw [if_neg hd, h0]
    rw [hmod_eq]
    have hcount : (∑ t ∈ ValidT.attach, if IsDoorRay hn x a t.1 then 1 else 0) =
        Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T} := by
      have h1 : (∑ t ∈ ValidT.attach, if IsDoorRay hn x a t.1 then 1 else 0) =
          (ValidT.attach.filter (fun t => IsDoorRay hn x a t.1)).card :=
        (Finset.card_filter _ _).symm
      have h2 : (ValidT.attach.filter (fun t => IsDoorRay hn x a t.1)).card =
          (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card := by
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
        · intro t₁ _ t₂ _ heq; exact Subtype.ext heq
        · intro T hT
          have hdoor : IsDoorRay hn x a T := (Finset.mem_filter.mp hT).2
          have hTv : T ∈ ValidT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdoor.1⟩
          exact ⟨⟨T, hTv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hdoor⟩, rfl⟩
      have h3 : Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T} =
          (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext T; simp
      rw [h1, h2, h3]
    rw [hcount]
    exact Nat.odd_iff.mp hodd_rays
  have hlhs_odd : Odd (∑ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card) :=
    hdouble ▸ hrhs_odd
  -- Therefore some B ∈ Verts has odd door degree!
  have hex_oddB : ∃ B ∈ Verts, Odd (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card := by
    by_contra hall
    push Not at hall
    have heven : Even (∑ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card) := by
      rw [Nat.even_iff, Finset.sum_nat_mod]
      have h0 : ∀ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card % 2 = 0 := by
        intro B hB
        rcases Nat.mod_two_eq_zero_or_one (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card with h0 | h1
        · exact h0
        · exact absurd (Nat.odd_iff.mpr h1) (hall B hB)
      rw [Finset.sum_eq_zero h0]; norm_num
    exact (Nat.not_even_iff_odd.mpr hlhs_odd) heven
  obtain ⟨B, hBV, hoddB⟩ := hex_oddB
  obtain ⟨_, hBcard, r, hr0, hrpos⟩ := Finset.mem_filter.mp hBV
  -- Define β p = h p r ≥ 0
  refine ⟨fun p => h p r, ?_, hh_sum r, ?_⟩
  · intro p
    dsimp only
    by_cases hpB : p ∈ B
    · rw [hr0 p hpB]
    · exact le_of_lt (hrpos p hpB)
  · -- Row parity: B must either hit k₀ or hit every k ≠ k₀!
    by_contra hneither
    push Not at hneither
    obtain ⟨hno_k0, k_miss, hk_ne, hno_kmiss⟩ := hneither
    have hB_no_k0 : ∀ p ∈ B, p.1.1 ≠ k₀ := fun p hp hk => hno_k0 p hk (hr0 p hp)
    have hB_no_km : ∀ p ∈ B, p.1.1 ≠ k_miss := fun p hp hk => hno_kmiss p hk (hr0 p hp)
    by_cases hlt : k_miss.1 < n - 2
    · -- Missing coordinate < n - 2 → door degree is 0 (even)!
      have hempty : ValidT.attach.filter (fun t => doorOf t ⊆ B) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hsub
        let j : Fin (n - 2) := ⟨k_miss.1, hlt⟩
        let p : Idx := ⟨(⟨j.1, by omega⟩, t.1 j), (Finset.mem_filter.mp t.2).2 j⟩
        have hp_door : p ∈ doorOf t := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hpB : p ∈ B := hsub hp_door
        exact hB_no_km p hpB (Fin.ext rfl)
      rw [hempty, Finset.card_empty] at hoddB
      exact (by decide : ¬ Odd 0) hoddB
    · -- Missing coordinate must be k₁ = n - 2!
      have hkm_eq : k_miss = k₁ := by
        apply Fin.ext
        have h1 : k_miss.1 < n := k_miss.2
        have h2 : k_miss.1 ≠ n - 1 := fun heq => hk_ne (Fin.ext heq)
        show k_miss.1 = n - 2
        omega
      have hB_lt : ∀ p ∈ B, p.1.1.1 < n - 2 := by
        intro p hp
        have h1 : p.1.1.1 < n := p.1.1.2
        have h2 : p.1.1.1 ≠ n - 1 := fun heq => hB_no_k0 p hp (Fin.ext heq)
        have h3 : p.1.1.1 ≠ n - 2 := fun heq => hB_no_km p hp (hkm_eq ▸ Fin.ext heq)
        omega
      -- Fiber of B at each j : Fin (n - 2)
      let fib : Fin (n - 2) → Finset (Fin 3) := fun j =>
        (B.filter (fun p => p.1.1 = ⟨j.1, by omega⟩)).image (fun p => p.1.2)
      have hfib_card : ∀ j : Fin (n - 2),
          (fib j).card = (B.filter (fun p => p.1.1 = ⟨j.1, by omega⟩)).card := by
        intro j
        refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
      have hsum_fib : ∑ j : Fin (n - 2), (fib j).card = n - 1 := by
        have h1 : ∑ j : Fin (n - 2), (fib j).card =
            ∑ j : Fin (n - 2), (B.filter (fun p => p.1.1 = ⟨j.1, by omega⟩)).card :=
          Finset.sum_congr rfl fun j _ => hfib_card j
        have h2 : B.card = ∑ j : Fin (n - 2), (B.filter (fun p => p.1.1 = ⟨j.1, by omega⟩)).card := by
          have ha : B.card = ∑ p ∈ B, ∑ j : Fin (n - 2), if p.1.1 = ⟨j.1, by omega⟩ then 1 else 0 := by
            rw [Finset.card_eq_sum_ones]
            refine Finset.sum_congr rfl fun p hp => ?_
            symm
            rw [Finset.sum_eq_single (⟨p.1.1.1, hB_lt p hp⟩ : Fin (n - 2))]
            · simp
            · intro j _ hj
              have hne : p.1.1 ≠ ⟨j.1, by omega⟩ := fun heq => hj (Fin.ext (congrArg Fin.val heq).symm)
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [ha, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_filter]
        rw [h1, ← h2, hBcard]
      -- By pigeonhole, some j₂ has (fib j₂).card = 2!
      have hex_two : ∃ j₂ : Fin (n - 2), (fib j₂).card = 2 := by
        have hge2 : ∃ j₂ : Fin (n - 2), 2 ≤ (fib j₂).card := by
          by_contra hall
          push Not at hall
          have hle1 : ∀ j : Fin (n - 2), (fib j).card ≤ 1 := fun j => Nat.lt_succ_iff.mp (hall j)
          have hsum_le : ∑ j : Fin (n - 2), (fib j).card ≤ ∑ _j : Fin (n - 2), (1 : ℕ) :=
            Finset.sum_le_sum fun j _ => hle1 j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
          omega
        obtain ⟨j₂, hj₂⟩ := hge2
        have hle2 : (fib j₂).card ≤ 2 := by
          have hsub : fib j₂ ⊆ Finset.univ.erase (a ⟨j₂.1, by omega⟩) := by
            intro b hb
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
            have hpk := (Finset.mem_filter.mp hp).2
            exact Finset.mem_erase.mpr ⟨hpk ▸ p.2, Finset.mem_univ _⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
          omega
        exact ⟨j₂, le_antisymm hle2 hj₂⟩
      -- Bijection between ValidT.attach.filter (doorOf · ⊆ B) and Fintype.piFinset fib
      have hcard_prod : (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card =
          ∏ j : Fin (n - 2), (fib j).card := by
        rw [← Fintype.card_piFinset]
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht
          have hsub : doorOf t ⊆ B := (Finset.mem_filter.mp ht).2
          refine Fintype.mem_piFinset.mpr fun j => ?_
          let p : Idx := ⟨(⟨j.1, by omega⟩, t.1 j), (Finset.mem_filter.mp t.2).2 j⟩
          have hpB : p ∈ B := hsub (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpB, rfl⟩, rfl⟩
        · intro t₁ _ t₂ _ heq; exact Subtype.ext heq
        · intro T hT
          have hTfib := Fintype.mem_piFinset.mp hT
          have hTvalid : T ∈ ValidT := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
            obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp (hTfib j)
            have hpk := (Finset.mem_filter.mp hp).2
            rw [← hpb, ← hpk]
            exact p.2
          refine ⟨⟨T, hTvalid⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
          intro p hp
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨p', hp', hpb'⟩ := Finset.mem_image.mp (hTfib j)
          obtain ⟨hp'B, hp'k⟩ := Finset.mem_filter.mp hp'
          have hpeq : (⟨(⟨j.1, by omega⟩, T j), (Finset.mem_filter.mp hTvalid).2 j⟩ : Idx) = p' :=
            Subtype.ext (Prod.ext hp'k.symm hpb'.symm)
          exact hpeq ▸ hp'B
      obtain ⟨j₂, hj₂⟩ := hex_two
      have hdvd : 2 ∣ (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card := by
        have h1 : (fib j₂).card ∣ ∏ j : Fin (n - 2), (fib j).card :=
          Finset.dvd_prod_of_mem (fun j => (fib j).card) (Finset.mem_univ j₂)
        rw [hj₂, ← hcard_prod] at h1
        exact h1
      have heven : Even (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card := even_iff_two_dvd.mpr hdvd
      exact (Nat.not_even_iff_odd.mpr hoddB) heven

/- ### Section 5: Constant bound `VC_n(C) ≤ 2` for every convex set in `ℝ^{n+1}` (`n ≥ 2`) -/

/-- Every convex set in `ℝ^{n+1}` for `n ≥ 2` has additive `VC_n` dimension at most `2`. -/
lemma hasAddVCNDimAtMost_two_of_convex_rn_add_one {n : ℕ} (hn : 2 ≤ n)
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C n 2 := by
  classical
  intro x₀ y₀ hxy₀
  have hxy₀' : ∀ i s, y₀ s + gridPt x₀ i ∈ C ↔ i ∈ s := hxy₀
  -- Step 1: Perturb x₀ to a generic grid x preserving convex shattering
  obtain ⟨ε₁, hε₁, hopen₁⟩ := exists_strict_separator_of_shatters hC hxy₀'
  obtain ⟨x, hx_close, hgen⟩ := exists_generic_grid_close x₀ hε₁
  obtain ⟨C₁, hC₁, hxy₁⟩ := hopen₁ x y₀ hx_close (fun s r => by simp [hε₁])
  -- Step 2: Find an apex a* with an odd number of door rays
  obtain ⟨a, hodd_rays⟩ := exists_odd_door_rays_apex hn hC₁ hxy₁ hgen
  -- Step 3: Define the two special subsets Spos and Sneg
  let k₀ : Fin n := ⟨n - 1, by omega⟩
  let Epos : Set (Fin n → Fin 3) := {i | i k₀ ≠ a k₀ ∧ ∀ k, k ≠ k₀ → i k = a k}
  let Eneg : Set (Fin n → Fin 3) := {i | i k₀ = a k₀ ∧ ∀ k, k ≠ k₀ → i k ≠ a k}
  let Spos : Set (Fin n → Fin 3) := Eposᶜ
  let Sneg : Set (Fin n → Fin 3) := Enegᶜ
  have hS_ne : Sneg ≠ Spos := by
    intro heq
    let i₀ : Fin n → Fin 3 := Function.update a k₀ (otherFin3 (a k₀)).1
    have hi_in_Epos : i₀ ∈ Epos := by
      refine ⟨?_, fun k hk => by simp [i₀, hk]⟩
      simp [i₀, (otherFin3 (a k₀)).2]
    have hi_not_Eneg : i₀ ∉ Eneg := fun h => (otherFin3 (a k₀)).2 (by simpa [i₀] using h.1)
    have hmem : i₀ ∈ Sneg := hi_not_Eneg
    rw [heq] at hmem
    exact hmem hi_in_Epos
  -- Step 4: Perturb ONLY y₀ Sneg so d = y Sneg - y Spos avoids all n-column spans of signedDiff
  obtain ⟨ε₂, hε₂, hopen₂⟩ := exists_strict_separator_of_shatters hC₁ hxy₁
  have hspan : ∀ f : Fin n → NonApexIdx n a, Function.Injective f →
      ∃ w : Fin (n + 1) → ℝ,
        (Matrix.of (fun r (j : Fin (n + 1)) =>
          if h : j.1 < n then signedDiff hn x a (f ⟨j.1, h⟩) r else w r)).det ≠ 0 := by
    intro f hf
    have hcard_im : (Finset.univ.image f).card < Fintype.card (NonApexIdx n a) := by
      rw [card_nonApexIdx]
      calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
        _ < 2 * n := by omega
    have hcompl_ne : (Finset.univ.image f)ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h1 : (Finset.univ.image f)ᶜ.card = 0 := by rw [hemp, Finset.card_empty]
      rw [Finset.card_compl] at h1
      omega
    obtain ⟨p_ex, hp_ex⟩ := hcompl_ne
    have hp_not : p_ex ∉ Finset.univ.image f := Finset.mem_compl.mp hp_ex
    refine ⟨signedDiff hn x a p_ex, ?_⟩
    let cols : Fin (n + 1) → NonApexIdx n a := fun j =>
      if hj : j.1 < n then f ⟨j.1, hj⟩ else p_ex
    have hinj : Function.Injective cols := by
      intro j₁ j₂ heq
      by_cases h1 : j₁.1 < n <;> by_cases h2 : j₂.1 < n
      · simp only [cols, h1, h2, dite_true] at heq
        have := hf heq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) this)
      · simp only [cols, h1, h2, dite_true, dite_false] at heq
        exact absurd (Finset.mem_image.mpr ⟨⟨j₁.1, h1⟩, Finset.mem_univ _, heq⟩) hp_not
      · simp only [cols, h1, h2, dite_true, dite_false] at heq
        exact absurd (Finset.mem_image.mpr ⟨⟨j₂.1, h2⟩, Finset.mem_univ _, heq.symm⟩) hp_not
      · exact Fin.ext (by omega)
    have hmat_eq :
        Matrix.of (fun r (j : Fin (n + 1)) =>
          if h : j.1 < n then signedDiff hn x a (f ⟨j.1, h⟩) r else signedDiff hn x a p_ex r) =
        subDiffMatrix x a cols * Matrix.diagonal (fun j => idxSign hn (cols j)) := by
      ext r j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, subDiffMatrix]
      by_cases hj : j.1 < n
      · simp only [hj, dite_true, cols]
        rw [signedDiff_eq_smul]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      · simp only [hj, dite_false, cols]
        rw [signedDiff_eq_smul]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
    rw [hmat_eq, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (hgen a cols hinj) ?_
    exact Finset.prod_ne_zero_iff.mpr fun j _ => idxSign_ne_zero hn (cols j)
  obtain ⟨u, hu_close, hd_gen⟩ :=
    exists_vec_avoiding_n_spans (signedDiff hn x a) hspan (y₀ Spos) (y₀ Sneg) hε₂
  let y : Set (Fin n → Fin 3) → (Fin (n + 1) → ℝ) := fun s => if s = Sneg then u else y₀ s
  have hy_close : ∀ s r, |y s r - y₀ s r| < ε₂ := by
    intro s r
    by_cases hs : s = Sneg
    · simpa [y, hs] using hu_close r
    · simp [y, hs, hε₂]
  obtain ⟨C₂, hC₂, hxy₂⟩ := hopen₂ x y (fun k b r => by simp [hε₂]) hy_close
  have hd_eq : y Sneg - y Spos = u - y₀ Spos := by
    simp [y, hS_ne.symm]
  -- Step 5: Apply bipartite parity handshaking to obtain winning conic representation β
  obtain ⟨β, hβ_nn, hβ_sum, hwin⟩ :=
    exists_winning_conic_repr hn hgen a hodd_rays (y Sneg - y Spos) (hd_eq ▸ hd_gen)
  -- Helper: gridPt difference under single-coordinate update
  have hgrid_upd : ∀ (i : Fin n → Fin 3) (k : Fin n) (b : Fin 3),
      gridPt x (Function.update i k b) - gridPt x i = x k b - x k (i k) := by
    intro i k b
    unfold gridPt
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [Function.update_of_ne hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  -- Step 6: Primal convex-combination contradiction in BOTH winning cases!
  let M : ℝ := ∑ p : NonApexIdx n a, β p
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ => hβ_nn p
  have h1M_pos : 0 < 1 + M := by linarith
  let w : Option (NonApexIdx n a) → ℝ := fun o =>
    match o with
    | none => 1 / (1 + M)
    | some p => β p / (1 + M)
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), 0 ≤ w o := by
    intro o _
    cases o with
    | none => exact div_nonneg zero_le_one (le_of_lt h1M_pos)
    | some p => exact div_nonneg (hβ_nn p) (le_of_lt h1M_pos)
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), w o = 1 := by
    rw [Fintype.sum_option]
    simp only [w, ← Finset.sum_div]
    change 1 / (1 + M) + M / (1 + M) = 1
    field_simp [ne_of_gt h1M_pos]
  rcases hwin with ⟨p₀, hp₀_k, hp₀_zero⟩ | hall_neg
  · -- Case 1: β p₀ = 0 at k₀ = n - 1 → y Spos + gridPt x q₁ ∈ C₂ (contradiction!)
    let b₀ : Fin 3 := p₀.1.2
    have hb₀_ne : b₀ ≠ a k₀ := by
      dsimp [b₀, k₀]; rw [← hp₀_k]; exact p₀.2
    let b₁ : Fin 3 := thirdFin3 (a k₀) b₀
    have hb₁_ne_a : b₁ ≠ a k₀ := thirdFin3_ne_left hb₀_ne.symm
    let q₁ : Fin n → Fin 3 := Function.update a k₀ b₁
    have hq₁_not_Spos : q₁ ∉ Spos := by
      intro hmem
      exact hmem ⟨by simpa [q₁] using hb₁_ne_a, fun k hk => by simp [q₁, hk]⟩
    have hq₁_in_Sneg : q₁ ∈ Sneg := fun h => hb₁_ne_a (by simpa [q₁] using h.1)
    let pts : Option (NonApexIdx n a) → (Fin (n + 1) → ℝ) := fun o =>
      match o with
      | none => y Sneg + gridPt x q₁
      | some p =>
          if p.1.1 = k₀ then y Spos + gridPt x a
          else y Spos + gridPt x (Function.update q₁ p.1.1 p.1.2)
    have hpts_mem : ∀ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), pts o ∈ C₂ := by
      intro o _
      cases o with
      | none => exact (hxy₂ q₁ Sneg).mpr hq₁_in_Sneg
      | some p =>
        dsimp [pts]
        split_ifs with hpk
        · exact (hxy₂ a Spos).mpr (fun h => h.1 rfl)
        · refine (hxy₂ _ Spos).mpr (fun h => ?_)
          have h1 := h.2 p.1.1 hpk
          simp only [Function.update_self] at h1
          exact p.2 h1
    have hcomb_eq : ∑ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), w o • pts o =
        y Spos + gridPt x q₁ := by
      rw [Fintype.sum_option]
      have hterm : ∀ p : NonApexIdx n a,
          β p • pts (some p) = β p • (y Spos + gridPt x q₁) - β p • signedDiff hn x a p := by
        intro p
        dsimp [pts]
        split_ifs with hpk
        · by_cases hpb : p.1.2 = b₀
          · have hpeq : p = p₀ := Subtype.ext (Prod.ext (hpk.trans hp₀_k.symm) hpb)
            rw [hpeq, hp₀_zero]; simp
          · have hpb1 : p.1.2 = b₁ := fin3_eq_of_ne_ne hb₀_ne.symm (hpk ▸ p.2) hpb
            have hdiff : gridPt x q₁ - gridPt x a = signedDiff hn x a p := by
              rw [hgrid_upd a k₀ b₁]
              unfold signedDiff
              dsimp only [k₀] at hpk ⊢
              simp only [hpk, ite_true, hpb1]
            rw [← hdiff]; module
        · have hdiff : gridPt x q₁ - gridPt x (Function.update q₁ p.1.1 p.1.2) =
              signedDiff hn x a p := by
            have h1 := hgrid_upd q₁ p.1.1 p.1.2
            have hq1_p : q₁ p.1.1 = a p.1.1 := Function.update_of_ne hpk _ _
            unfold signedDiff
            dsimp only [k₀] at hpk
            simp only [hpk, ite_false]
            ext r
            have h1r := congrFun h1 r
            simp only [Pi.sub_apply, hq1_p] at h1r ⊢
            linarith
          rw [← hdiff]; module
      have hscaled : (1 + M) • (w none • pts none + ∑ p : NonApexIdx n a, w (some p) • pts (some p)) =
          (1 + M) • (y Spos + gridPt x q₁) := by
        rw [smul_add, Finset.smul_sum]
        have hnone : (1 + M) • (w none • pts none) = y Sneg + gridPt x q₁ := by
          rw [smul_smul]; dsimp [w, pts]
          have h1 : (1 + M) * (1 / (1 + M)) = 1 := by field_simp [ne_of_gt h1M_pos]
          rw [h1, one_smul]
        have hsome : ∑ p : NonApexIdx n a, (1 + M) • (w (some p) • pts (some p)) =
            ∑ p : NonApexIdx n a, (β p • (y Spos + gridPt x q₁) - β p • signedDiff hn x a p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [smul_smul]; dsimp [w]
          have h1 : (1 + M) * (β p / (1 + M)) = β p := by field_simp [ne_of_gt h1M_pos]
          rw [h1, hterm p]
        rw [hnone, hsome, Finset.sum_sub_distrib, ← Finset.sum_smul, hβ_sum]
        change (y Sneg + gridPt x q₁) + (M • (y Spos + gridPt x q₁) - (y Sneg - y Spos)) =
          (1 + M) • (y Spos + gridPt x q₁)
        module
      exact smul_right_injective _ (ne_of_gt h1M_pos) hscaled
    have hmemC₂ : y Spos + gridPt x q₁ ∈ C₂ := by
      rw [← hcomb_eq]
      exact hC₂.sum_mem hw_nn hw_sum hpts_mem
    exact hq₁_not_Spos ((hxy₂ q₁ Spos).mp hmemC₂)
  · -- Case 2: For every k ≠ k₀, ∃ p with p.1.1 = k and β p = 0 → y Sneg + gridPt x qneg ∈ C₂!
    let b_zero : ∀ k : Fin n, k ≠ k₀ → NonApexIdx n a := fun k hk => Classical.choose (hall_neg k hk)
    have hb_zero_k : ∀ k hk, (b_zero k hk).1.1 = k := fun k hk => (Classical.choose_spec (hall_neg k hk)).1
    have hb_zero_val : ∀ k hk, β (b_zero k hk) = 0 := fun k hk => (Classical.choose_spec (hall_neg k hk)).2
    let qneg : Fin n → Fin 3 := fun k =>
      if hk : k = k₀ then a k₀ else thirdFin3 (a k) (b_zero k hk).1.2
    have hqneg_ne_a : ∀ k, k ≠ k₀ → qneg k ≠ a k := by
      intro k hk
      simp only [qneg, hk, dite_false]
      have hne : (b_zero k hk).1.2 ≠ a k := by
        have h2 := (b_zero k hk).2; rwa [hb_zero_k k hk] at h2
      exact thirdFin3_ne_left hne.symm
    have hqneg_not_Sneg : qneg ∉ Sneg := by
      intro hmem
      exact hmem ⟨by simp [qneg], hqneg_ne_a⟩
    have hqneg_in_Spos : qneg ∈ Spos := fun h => h.1 (by simp [qneg])
    let pts : Option (NonApexIdx n a) → (Fin (n + 1) → ℝ) := fun o =>
      match o with
      | none => y Spos + gridPt x qneg
      | some p =>
          if p.1.1 = k₀ then y Sneg + gridPt x (Function.update qneg k₀ p.1.2)
          else y Sneg + gridPt x (Function.update qneg p.1.1 (a p.1.1))
    have hpts_mem : ∀ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), pts o ∈ C₂ := by
      intro o _
      cases o with
      | none => exact (hxy₂ qneg Spos).mpr hqneg_in_Spos
      | some p =>
        dsimp [pts]
        split_ifs with hpk
        · refine (hxy₂ _ Sneg).mpr (fun h => ?_)
          have h1 := h.1
          simp only [Function.update_self] at h1
          exact (hpk ▸ p.2) h1
        · refine (hxy₂ _ Sneg).mpr (fun h => ?_)
          have h1 := h.2 p.1.1 hpk
          simp only [Function.update_self] at h1
          exact h1 rfl
    have hcomb_eq : ∑ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), w o • pts o =
        y Sneg + gridPt x qneg := by
      rw [Fintype.sum_option]
      have hterm : ∀ p : NonApexIdx n a,
          β p • pts (some p) = β p • (y Sneg + gridPt x qneg) + β p • signedDiff hn x a p := by
        intro p
        dsimp [pts]
        split_ifs with hpk
        · have hdiff : gridPt x (Function.update qneg k₀ p.1.2) - gridPt x qneg =
              signedDiff hn x a p := by
            rw [hgrid_upd qneg k₀ p.1.2]
            have hqk : qneg k₀ = a k₀ := by simp [qneg]
            unfold signedDiff
            dsimp only [k₀] at hpk hqk ⊢
            simp only [hpk, ite_true, hqk]
          rw [← hdiff]; module
        · by_cases hpb : p.1.2 = (b_zero p.1.1 hpk).1.2
          · have hpeq : p = b_zero p.1.1 hpk :=
              Subtype.ext (Prod.ext (hb_zero_k p.1.1 hpk).symm hpb)
            rw [hpeq, hb_zero_val p.1.1 hpk]; simp
          · have hne_bz : (b_zero p.1.1 hpk).1.2 ≠ a p.1.1 := by
              have h2 := (b_zero p.1.1 hpk).2; rwa [hb_zero_k p.1.1 hpk] at h2
            have hpb_eq : p.1.2 = qneg p.1.1 := by
              simp only [qneg, hpk, dite_false]
              exact fin3_eq_of_ne_ne hne_bz.symm p.2 hpb
            have hdiff : gridPt x (Function.update qneg p.1.1 (a p.1.1)) - gridPt x qneg =
                signedDiff hn x a p := by
              rw [hgrid_upd qneg p.1.1 (a p.1.1)]
              unfold signedDiff
              dsimp only [k₀] at hpk
              simp only [hpk, ite_false, hpb_eq]
            rw [← hdiff]; module
      have hscaled : (1 + M) • (w none • pts none + ∑ p : NonApexIdx n a, w (some p) • pts (some p)) =
          (1 + M) • (y Sneg + gridPt x qneg) := by
        rw [smul_add, Finset.smul_sum]
        have hnone : (1 + M) • (w none • pts none) = y Spos + gridPt x qneg := by
          rw [smul_smul]; dsimp [w, pts]
          have h1 : (1 + M) * (1 / (1 + M)) = 1 := by field_simp [ne_of_gt h1M_pos]
          rw [h1, one_smul]
        have hsome : ∑ p : NonApexIdx n a, (1 + M) • (w (some p) • pts (some p)) =
            ∑ p : NonApexIdx n a, (β p • (y Sneg + gridPt x qneg) + β p • signedDiff hn x a p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [smul_smul]; dsimp [w]
          have h1 : (1 + M) * (β p / (1 + M)) = β p := by field_simp [ne_of_gt h1M_pos]
          rw [h1, hterm p]
        rw [hnone, hsome, Finset.sum_add_distrib, ← Finset.sum_smul, hβ_sum]
        change (y Spos + gridPt x qneg) + (M • (y Sneg + gridPt x qneg) + (y Sneg - y Spos)) =
          (1 + M) • (y Sneg + gridPt x qneg)
        module
      exact smul_right_injective _ (ne_of_gt h1M_pos) hscaled
    have hmemC₂ : y Sneg + gridPt x qneg ∈ C₂ := by
      rw [← hcomb_eq]
      exact hC₂.sum_mem hw_nn hw_sum hpts_mem
    exact hqneg_not_Sneg ((hxy₂ qneg Sneg).mp hmemC₂)

/- ### Section 6: Classical `n = 1` bound `VC(C) ≤ 3` for every convex set in `ℝ²` -/

/-- Helper for `n = 1`: once `y {b, b'} - y {a, a'} = c₁ • (x a - q) + c₂ • (x b - q)` with
`c₁, c₂ ≥ 0` and `q` on both open segments `(x a, x a')` and `(x b, x b')`, convex shattering
fails by a 2-way dichotomy on `c₁ (1 - t_a) ≤ c₂ t_a`. -/
lemma convex_quad_contradiction {C : Set (Fin 2 → ℝ)} (hC : Convex ℝ C)
    {x : Fin 4 → (Fin 2 → ℝ)} {y : Set (Fin 4) → (Fin 2 → ℝ)}
    (hxy : ∀ i s, y s + x i ∈ C ↔ i ∈ s)
    {a a' b b' : Fin 4} (hba : b ≠ a) (hba' : b ≠ a') (ha'b : a' ≠ b) (ha'b' : a' ≠ b')
    {ta tb c₁ c₂ : ℝ} (hta0 : 0 < ta) (hta1 : ta < 1) (htb0 : 0 < tb) (htb1 : tb < 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {q : Fin 2 → ℝ}
    (hqa : q = ta • x a + (1 - ta) • x a')
    (hqb : q = tb • x b + (1 - tb) • x b')
    (hd : y ({b, b'} : Set (Fin 4)) - y ({a, a'} : Set (Fin 4)) =
      c₁ • (x a - q) + c₂ • (x b - q)) : False := by
  let Sp : Set (Fin 4) := {a, a'}
  let Sm : Set (Fin 4) := {b, b'}
  have hmem_a : y Sp + x a ∈ C := (hxy a Sp).mpr (Or.inl rfl)
  have hmem_a' : y Sp + x a' ∈ C := (hxy a' Sp).mpr (Or.inr rfl)
  have hmem_b : y Sm + x b ∈ C := (hxy b Sm).mpr (Or.inl rfl)
  have hmem_b' : y Sm + x b' ∈ C := (hxy b' Sm).mpr (Or.inr rfl)
  rcases le_total (c₁ * (1 - ta)) (c₂ * ta) with hle | hge
  · -- Branch 1: y Sp + x b ∈ C!
    have h1c_pos : 0 < 1 + c₂ := by linarith
    let w₀ : ℝ := 1 / (1 + c₂)
    let w₁ : ℝ := (c₂ * ta - c₁ * (1 - ta)) / (1 + c₂)
    let w₂ : ℝ := ((c₂ + c₁) * (1 - ta)) / (1 + c₂)
    have hw₀ : 0 ≤ w₀ := div_nonneg zero_le_one (le_of_lt h1c_pos)
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (le_of_lt h1c_pos)
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt h1c_pos)
    have hsum1 : w₀ + w₁ + w₂ = 1 := by
      dsimp [w₀, w₁, w₂]; field_simp [ne_of_gt h1c_pos]; ring
    have hpt_eq : w₀ • (y Sm + x b) + w₁ • (y Sp + x a) + w₂ • (y Sp + x a') = y Sp + x b := by
      have hsc : (1 + c₂) • (w₀ • (y Sm + x b) + w₁ • (y Sp + x a) + w₂ • (y Sp + x a')) =
          (1 + c₂) • (y Sp + x b) := by
        have h0 : (1 + c₂) * w₀ = 1 := by dsimp [w₀]; field_simp [ne_of_gt h1c_pos]
        have h1 : (1 + c₂) * w₁ = c₂ * ta - c₁ * (1 - ta) := by dsimp [w₁]; field_simp [ne_of_gt h1c_pos]
        have h2 : (1 + c₂) * w₂ = (c₂ + c₁) * (1 - ta) := by dsimp [w₂]; field_simp [ne_of_gt h1c_pos]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, h0, h1, h2]
        have hySm : y Sm = y Sp + c₁ • (x a - q) + c₂ • (x b - q) := by
          ext r
          have hdr := congrFun hd r
          simp only [Sm, Sp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdr ⊢
          linarith
        rw [hySm, hqa]
        module
      exact smul_right_injective _ (ne_of_gt h1c_pos) hsc
    have hmem : y Sp + x b ∈ C := by
      rw [← hpt_eq]
      let f : Fin 3 → (Fin 2 → ℝ) := ![y Sm + x b, y Sp + x a, y Sp + x a']
      let wf : Fin 3 → ℝ := ![w₀, w₁, w₂]
      have hsum_f : ∑ i ∈ (Finset.univ : Finset (Fin 3)), wf i • f i =
          w₀ • (y Sm + x b) + w₁ • (y Sp + x a) + w₂ • (y Sp + x a') := by
        simp [Fin.sum_univ_three, wf, f, add_assoc]
      rw [← hsum_f]
      refine hC.sum_mem (fun i _ => ?_) (by simp [Fin.sum_univ_three, wf, hsum1])
        (fun i _ => ?_)
      · fin_cases i <;> simpa [wf]
      · fin_cases i <;> simpa [f]
    have hb_in : b ∈ Sp := (hxy b Sp).mp hmem
    rcases hb_in with rfl | rfl
    · exact hba rfl
    · exact hba' rfl
  · -- Branch 2: y Sm + x a' ∈ C!
    let k : ℝ := c₁ * (1 - ta) / ta
    have hk_nn : 0 ≤ k := div_nonneg (mul_nonneg hc₁ (by linarith)) (le_of_lt hta0)
    have hc₂_le_k : c₂ ≤ k := by
      dsimp [k]; rw [le_div_iff₀ hta0]; linarith
    have h1k_pos : 0 < 1 + k := by linarith
    let w₀ : ℝ := 1 / (1 + k)
    let w₁ : ℝ := ((k - c₂) * tb + c₂) / (1 + k)
    let w₂ : ℝ := ((k - c₂) * (1 - tb)) / (1 + k)
    have hw₀ : 0 ≤ w₀ := div_nonneg zero_le_one (le_of_lt h1k_pos)
    have hw₁ : 0 ≤ w₁ := div_nonneg (add_nonneg (mul_nonneg (by linarith) (le_of_lt htb0)) hc₂) (le_of_lt h1k_pos)
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt h1k_pos)
    have hsum1 : w₀ + w₁ + w₂ = 1 := by
      dsimp [w₀, w₁, w₂]; field_simp [ne_of_gt h1k_pos]; ring
    have hpt_eq : w₀ • (y Sp + x a') + w₁ • (y Sm + x b) + w₂ • (y Sm + x b') = y Sm + x a' := by
      have hsc : (1 + k) • (w₀ • (y Sp + x a') + w₁ • (y Sm + x b) + w₂ • (y Sm + x b')) =
          (1 + k) • (y Sm + x a') := by
        have h0 : (1 + k) * w₀ = 1 := by dsimp [w₀]; field_simp [ne_of_gt h1k_pos]
        have h1 : (1 + k) * w₁ = (k - c₂) * tb + c₂ := by dsimp [w₁]; field_simp [ne_of_gt h1k_pos]
        have h2 : (1 + k) * w₂ = (k - c₂) * (1 - tb) := by dsimp [w₂]; field_simp [ne_of_gt h1k_pos]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, h0, h1, h2]
        have hrel : c₁ • (x a - q) = (-k) • (x a' - q) := by
          have h1' : ta • (x a - q) = (-(1 - ta)) • (x a' - q) := by
            rw [hqa]; module
          have h2' : x a - q = (-(1 - ta) / ta) • (x a' - q) := by
            apply smul_right_injective _ (ne_of_gt hta0)
            dsimp only
            rw [h1', smul_smul]
            have : ta * (-(1 - ta) / ta) = -(1 - ta) := by field_simp [ne_of_gt hta0]
            rw [this]
          rw [h2', smul_smul]
          congr 1; dsimp [k]; ring
        have hySp : y Sp = y Sm + k • (x a' - q) - c₂ • (x b - q) := by
          have hd' : y Sm - y Sp = (-k) • (x a' - q) + c₂ • (x b - q) := by
            simpa [Sm, Sp, hrel] using hd
          ext r
          have hdr := congrFun hd' r
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdr ⊢
          linarith
        rw [hySp, hqb]
        module
      exact smul_right_injective _ (ne_of_gt h1k_pos) hsc
    have hmem : y Sm + x a' ∈ C := by
      rw [← hpt_eq]
      let f : Fin 3 → (Fin 2 → ℝ) := ![y Sp + x a', y Sm + x b, y Sm + x b']
      let wf : Fin 3 → ℝ := ![w₀, w₁, w₂]
      have hsum_f : ∑ i ∈ (Finset.univ : Finset (Fin 3)), wf i • f i =
          w₀ • (y Sp + x a') + w₁ • (y Sm + x b) + w₂ • (y Sm + x b') := by
        simp [Fin.sum_univ_three, wf, f, add_assoc]
      rw [← hsum_f]
      refine hC.sum_mem (fun i _ => ?_) (by simp [Fin.sum_univ_three, wf, hsum1])
        (fun i _ => ?_)
      · fin_cases i <;> simpa [wf]
      · fin_cases i <;> simpa [f]
    have ha'_in : a' ∈ Sm := (hxy a' Sm).mp hmem
    rcases ha'_in with rfl | rfl
    · exact ha'b rfl
    · exact ha'b' rfl

/-- Every convex set in `ℝ²` (`Fin 2 → ℝ`) has additive VC dimension at most `3`. -/
lemma hasAddVCDimAtMost_three_of_convex_fin2 {C : Set (Fin 2 → ℝ)} (hC : Convex ℝ C) :
    HasAddVCDimAtMost C 3 := by
  classical
  intro x y hxy
  -- Step 1: Non-trivial affine (Radon) dependence α : Fin 4 → ℝ
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun α => ![∑ i, α i * x i 0, ∑ i, α i * x i 1, ∑ i, α i]
      map_add' := fun α β => by
        ext r; fin_cases r <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        ext r; fin_cases r <;> simp [mul_assoc, Finset.mul_sum] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hα_sum : ∑ i : Fin 4, α i = 0 := by
    have := congrFun (LinearMap.mem_ker.mp hα_mem) 2
    simpa [L] using this
  have hα_x : ∑ i : Fin 4, α i • x i = 0 := by
    ext r
    fin_cases r
    · have := congrFun (LinearMap.mem_ker.mp hα_mem) 0
      simpa [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    · have := congrFun (LinearMap.mem_ker.mp hα_mem) 1
      simpa [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  -- Helper: no single index i₀ can have strict sign opposite to all other indices
  have hno_singleton : ∀ (β : Fin 4 → ℝ),
      (∑ i, β i = 0) → (∑ i, β i • x i = 0) →
      ∀ i₀ : Fin 4, 0 < β i₀ → (∀ j : Fin 4, j ≠ i₀ → β j ≤ 0) → False := by
    intro β hβs hβx i₀ hpos hrest
    let S : Finset (Fin 4) := Finset.univ.erase i₀
    let w : Fin 4 → ℝ := fun j => (-β j) / β i₀
    have hw_nn : ∀ j ∈ S, 0 ≤ w j := fun j hj =>
      div_nonneg (by linarith [hrest j (Finset.ne_of_mem_erase hj)]) (le_of_lt hpos)
    have hw_sum : ∑ j ∈ S, w j = 1 := by
      rw [← Finset.sum_div]
      have h1 : ∑ j ∈ S, -β j = β i₀ := by
        have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i₀)
        rw [hβs] at hadd
        rw [Finset.sum_neg_distrib]
        linarith
      rw [h1, div_self (ne_of_gt hpos)]
    have hcomb : ∑ j ∈ S, w j • (y ({i₀}ᶜ) + x j) = y ({i₀}ᶜ) + x i₀ := by
      have h1 : ∑ j ∈ S, w j • (y ({i₀}ᶜ) + x j) =
          (∑ j ∈ S, w j) • y ({i₀}ᶜ) + ∑ j ∈ S, w j • x j := by
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [h1, hw_sum, one_smul]
      congr 1
      apply smul_right_injective _ (ne_of_gt hpos)
      dsimp only
      rw [Finset.smul_sum]
      have h2 : ∑ j ∈ S, β i₀ • (w j • x j) = ∑ j ∈ S, (-β j) • x j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]; dsimp [w]
        rw [mul_div_cancel₀ _ (ne_of_gt hpos)]
      rw [h2]
      have hadd := Finset.add_sum_erase Finset.univ (fun j => β j • x j) (Finset.mem_univ i₀)
      rw [hβx] at hadd
      have h3 : ∑ j ∈ S, (-β j) • x j = - ∑ j ∈ S, β j • x j := by
        simp [neg_smul, Finset.sum_neg_distrib]
      rw [h3]
      exact (eq_neg_of_add_eq_zero_left hadd).symm
    have hmem : y ({i₀}ᶜ) + x i₀ ∈ C := by
      rw [← hcomb]
      exact hC.sum_mem hw_nn hw_sum (fun j hj => (hxy j ({i₀}ᶜ)).mpr (Finset.ne_of_mem_erase hj))
    exact ((hxy i₀ ({i₀}ᶜ)).mp hmem) rfl
  -- Step 2: P and N both have card 2
  let P : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < α i)
  let N : Finset (Fin 4) := Finset.univ.filter (fun i => α i < 0)
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ i : Fin 4, α i ≤ 0 := fun i => by
      by_contra hgt; push Not at hgt
      have : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      simp [hemp] at this
    have hall0 : ∀ i : Fin 4, α i = 0 := fun i => by
      have hge : 0 ≤ -α i := by linarith [hle i]
      have hsum_neg : ∑ j : Fin 4, (-α j) = 0 := by rw [Finset.sum_neg_distrib, hα_sum, neg_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by linarith [hle j])).mp hsum_neg i (Finset.mem_univ i)
      linarith
    exact hα_ne (funext hall0)
  have hN_ne : N.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hge : ∀ i : Fin 4, 0 ≤ α i := fun i => by
      by_contra hlt; push Not at hlt
      have : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      simp [hemp] at this
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hge j)).mp hα_sum
    exact hα_ne (funext fun i => hall0 i (Finset.mem_univ i))
  have hP_ge2 : 2 ≤ P.card := by
    have hpos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
    by_contra hlt
    have h1 : P.card = 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_mem : i₀ ∈ P := hi₀ ▸ Finset.mem_singleton_self i₀
    have hi₀P : 0 < α i₀ := by simpa [P] using hi₀_mem
    have hrest : ∀ j : Fin 4, j ≠ i₀ → α j ≤ 0 := by
      intro j hj
      by_contra hgt; push Not at hgt
      have : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [hi₀, Finset.mem_singleton] at this
      exact hj this
    exact hno_singleton α hα_sum hα_x i₀ hi₀P hrest
  have hN_ge2 : 2 ≤ N.card := by
    have hpos : 1 ≤ N.card := Finset.card_pos.mpr hN_ne
    by_contra hlt
    have h1 : N.card = 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_mem : i₀ ∈ N := hi₀ ▸ Finset.mem_singleton_self i₀
    have hi₀N : α i₀ < 0 := by simpa [N] using hi₀_mem
    have hrest : ∀ j : Fin 4, j ≠ i₀ → (-α) j ≤ 0 := by
      intro j hj
      by_contra hgt; push Not at hgt
      simp only [Pi.neg_apply] at hgt
      have : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      rw [hi₀, Finset.mem_singleton] at this
      exact hj this
    exact hno_singleton (-α) (by simp [Finset.sum_neg_distrib, hα_sum])
      (by simp [neg_smul, Finset.sum_neg_distrib, hα_x]) i₀
      (by simp only [Pi.neg_apply]; linarith) hrest
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun i _ h1 h2 => by linarith
  have hPN_le : P.card + N.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hP_card : P.card = 2 := by omega
  have hN_card : N.card = 2 := by omega
  obtain ⟨i₀, i₂, hi₀₂, hP_eq⟩ := Finset.card_eq_two.mp hP_card
  obtain ⟨i₁, i₃, hi₁₃, hN_eq⟩ := Finset.card_eq_two.mp hN_card
  have hα₀ : 0 < α i₀ := by simpa [P] using (hP_eq ▸ Finset.mem_insert_self i₀ {i₂} : i₀ ∈ P)
  have hα₂ : 0 < α i₂ := by simpa [P] using (hP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂) : i₂ ∈ P)
  have hα₁ : α i₁ < 0 := by simpa [N] using (hN_eq ▸ Finset.mem_insert_self i₁ {i₃} : i₁ ∈ N)
  have hα₃ : α i₃ < 0 := by simpa [N] using (hN_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₃) : i₃ ∈ N)
  have h01 : i₀ ≠ i₁ := fun h => by linarith [h ▸ hα₀]
  have h03 : i₀ ≠ i₃ := fun h => by linarith [h ▸ hα₀]
  have h21 : i₂ ≠ i₁ := fun h => by linarith [h ▸ hα₂]
  have h23 : i₂ ≠ i₃ := fun h => by linarith [h ▸ hα₂]
  have hPN_univ : P ∪ N = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj, hP_card, hN_card, Fintype.card_fin])
  have hsum4 : ∀ {M : Type} [AddCommMonoid M] (f : Fin 4 → M),
      ∑ i : Fin 4, f i = f i₀ + f i₂ + (f i₁ + f i₃) := by
    intro M _ f
    rw [← hPN_univ, Finset.sum_union hdisj, hP_eq, hN_eq, Finset.sum_pair hi₀₂, Finset.sum_pair hi₁₃]
  -- Step 3: Crossing point q = t • x i₀ + (1 - t) • x i₂ = u • x i₁ + (1 - u) • x i₃
  let S : ℝ := α i₀ + α i₂
  have hS_pos : 0 < S := by linarith
  have hS_neg : (-α i₁) + (-α i₃) = S := by
    have h4 := hsum4 α
    rw [hα_sum] at h4
    dsimp [S]; linarith
  let t : ℝ := α i₀ / S
  let u : ℝ := (-α i₁) / S
  have ht0 : 0 < t := div_pos hα₀ hS_pos
  have ht1 : t < 1 := by dsimp [t, S]; rw [div_lt_one hS_pos]; linarith
  have hu0 : 0 < u := div_pos (by linarith) hS_pos
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one hS_pos]; linarith
  let q : Fin 2 → ℝ := t • x i₀ + (1 - t) • x i₂
  have hq_eq : q = u • x i₁ + (1 - u) • x i₃ := by
    apply smul_right_injective _ (ne_of_gt hS_pos)
    dsimp only
    have h1t : S * (1 - t) = α i₂ := by dsimp [t, S]; field_simp [ne_of_gt hS_pos]; ring
    have h1u : S * (1 - u) = -α i₃ := by dsimp [u]; field_simp [ne_of_gt hS_pos]; linarith
    have ht' : S * t = α i₀ := by dsimp [t]; field_simp [ne_of_gt hS_pos]
    have hu' : S * u = -α i₁ := by dsimp [u]; field_simp [ne_of_gt hS_pos]
    dsimp [q]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ht', h1t, hu', h1u]
    have h4 := hsum4 (fun i => α i • x i)
    rw [hα_x] at h4
    ext r
    have h4r := congrFun h4 r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4r ⊢
    linarith
  -- Step 4: v₀ = x i₀ - q and v₁ = x i₁ - q are linearly independent in ℝ²!
  let v₀ : Fin 2 → ℝ := x i₀ - q
  let v₁ : Fin 2 → ℝ := x i₁ - q
  -- Helper: a point x j cannot be a convex combination of two other points x k₁, x k₂
  have hno_seg : ∀ (j k₁ k₂ : Fin 4), j ≠ k₁ → j ≠ k₂ →
      ∀ (a₁ a₂ : ℝ), 0 ≤ a₁ → 0 ≤ a₂ → a₁ + a₂ = 1 →
      x j = a₁ • x k₁ + a₂ • x k₂ → False := by
    intro j k₁ k₂ hj1 hj2 a₁ a₂ ha₁ ha₂ hsum hxj
    let s : Set (Fin 4) := {k₁, k₂}
    have hmem : y s + x j ∈ C := by
      have heq : a₁ • (y s + x k₁) + a₂ • (y s + x k₂) = y s + x j := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hsum, one_smul, ← hxj]
      rw [← heq]
      exact hC ((hxy k₁ s).mpr (Or.inl rfl)) ((hxy k₂ s).mpr (Or.inr rfl)) ha₁ ha₂ hsum
    rcases (hxy j s).mp hmem with rfl | rfl
    · exact hj1 rfl
    · exact hj2 rfl
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv0
    have hxi0 : x i₀ = u • x i₁ + (1 - u) • x i₃ := by
      rw [← hq_eq]; exact sub_eq_zero.mp hv0
    exact hno_seg i₀ i₁ i₃ h01 h03 u (1 - u) (le_of_lt hu0) (by linarith) (by ring) hxi0
  have hv₁_ne : v₁ ≠ 0 := by
    intro hv1
    have hxi1 : x i₁ = t • x i₀ + (1 - t) • x i₂ := by
      change x i₁ = q; exact sub_eq_zero.mp hv1
    exact hno_seg i₁ i₀ i₂ h01.symm h21.symm t (1 - t) (le_of_lt ht0) (by linarith) (by ring) hxi1
  have hli : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      let r : ℝ := -c 0 / c 1
      have hv1_eq : v₁ = r • v₀ := by
        apply smul_right_injective _ hc1_ne
        dsimp only
        rw [smul_smul]; dsimp [r]
        have : c 1 * (-c 0 / c 1) = -c 0 := by field_simp [hc1_ne]
        rw [this, neg_smul]
        exact eq_neg_of_add_eq_zero_right h0
      rcases lt_trichotomy r 0 with hr_neg | hr0 | hr_pos
      · -- r < 0 → x i₃ - q = (-u / (1 - u) * r) • (x i₀ - q) with positive scalar!
        let r' : ℝ := (-u / (1 - u)) * r
        have hr'_pos : 0 < r' := by
          dsimp [r']
          have h1 : -u / (1 - u) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
          exact mul_pos_of_neg_of_neg h1 hr_neg
        have hxi3_sub : x i₃ - q = r' • v₀ := by
          have h1 : (1 - u) • (x i₃ - q) = (-u) • v₁ := by
            dsimp [v₁]; rw [hq_eq]; module
          have h2 : x i₃ - q = (-u / (1 - u)) • v₁ := by
            apply smul_right_injective _ (by linarith : (1 - u) ≠ 0)
            dsimp only
            rw [h1, smul_smul]
            have : (1 - u) * (-u / (1 - u)) = -u := by field_simp [show (1 - u) ≠ 0 by linarith]
            rw [this]
          rw [h2, hv1_eq, smul_smul]
        rcases le_or_gt r' 1 with hle1 | hgt1
        · have hxi3 : x i₃ = ((1 - r') * t + r') • x i₀ + ((1 - r') * (1 - t)) • x i₂ := by
            have h1 : x i₃ = (1 - r') • q + r' • x i₀ := by
              have := eq_add_of_sub_eq hxi3_sub; dsimp [v₀] at this; rw [this]; module
            rw [h1]; dsimp [q]; module
          exact hno_seg i₃ i₀ i₂ h03.symm h23.symm _ _
            (by nlinarith) (by nlinarith) (by ring) hxi3
        · have hxi0 : x i₀ = ((1 - 1 / r') * (1 - u) + 1 / r') • x i₃ + ((1 - 1 / r') * u) • x i₁ := by
            have h1 : x i₀ - q = (1 / r') • (x i₃ - q) := by
              rw [hxi3_sub, smul_smul, one_div_mul_cancel (ne_of_gt hr'_pos), one_smul]
            have h2 : x i₀ = (1 - 1 / r') • q + (1 / r') • x i₃ := by
              have := eq_add_of_sub_eq h1; rw [this]; module
            rw [h2, hq_eq]; module
          have hinv_le : 1 / r' ≤ 1 := by rw [div_le_one hr'_pos]; linarith
          exact hno_seg i₀ i₃ i₁ h03 h01 _ _
            (by nlinarith [div_pos one_pos hr'_pos]) (by nlinarith) (by ring) hxi0
      · exact hv₁_ne (by simpa [hr0] using hv1_eq)
      · rcases le_or_gt r 1 with hle1 | hgt1
        · have hxi1 : x i₁ = ((1 - r) * t + r) • x i₀ + ((1 - r) * (1 - t)) • x i₂ := by
            have h1 : x i₁ = (1 - r) • q + r • x i₀ := by
              have := eq_add_of_sub_eq hv1_eq; dsimp [v₀] at this; rw [this]; module
            rw [h1]; dsimp [q]; module
          exact hno_seg i₁ i₀ i₂ h01.symm h21.symm _ _
            (by nlinarith) (by nlinarith) (by ring) hxi1
        · have hxi0 : x i₀ = ((1 - 1 / r) * u + 1 / r) • x i₁ + ((1 - 1 / r) * (1 - u)) • x i₃ := by
            have h1 : x i₀ - q = (1 / r) • (x i₁ - q) := by
              change v₀ = (1 / r) • v₁
              rw [hv1_eq, smul_smul, one_div_mul_cancel (ne_of_gt hr_pos), one_smul]
            have h2 : x i₀ = (1 - 1 / r) • q + (1 / r) • x i₁ := by
              have := eq_add_of_sub_eq h1; rw [this]; module
            rw [h2, hq_eq]; module
          have hinv_le : 1 / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
          exact hno_seg i₀ i₁ i₃ h01 h03 _ _
            (by nlinarith [div_pos one_pos hr_pos]) (by nlinarith) (by ring) hxi0
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hv₀_ne
    intro j; fin_cases j <;> assumption
  -- Step 5: Decompose d = y {i₁, i₃} - y {i₀, i₂} in basis {v₀, v₁}
  let L2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun c => c 0 • v₀ + c 1 • v₁
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply]; module
      map_smul' := fun r c => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hL2_ker : LinearMap.ker L2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have h0 : ∑ i : Fin 2, c i • ![v₀, v₁] i = 0 := by
      simpa [Fin.sum_univ_two, L2] using LinearMap.mem_ker.mp hc
    exact funext (Fintype.linearIndependent_iff.mp hli c h0)
  have hL2_surj : Function.Surjective L2 := LinearMap.range_eq_top.mp
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).mp hL2_ker)
  obtain ⟨c, hc_eq⟩ := hL2_surj (y ({i₁, i₃} : Set (Fin 4)) - y ({i₀, i₂} : Set (Fin 4)))
  have hd_comb : y ({i₁, i₃} : Set (Fin 4)) - y ({i₀, i₂} : Set (Fin 4)) =
      c 0 • (x i₀ - q) + c 1 • (x i₁ - q) := hc_eq.symm
  -- Step 6: Flip signs of c 0 and c 1 by swapping (i₀ ↔ i₂) / (i₁ ↔ i₃) if negative
  have hflip0 : x i₀ - q = (-(1 - t) / t) • (x i₂ - q) := by
    apply smul_right_injective _ (ne_of_gt ht0)
    dsimp only
    have h1 : t • (x i₀ - q) = (-(1 - t)) • (x i₂ - q) := by dsimp [q]; module
    rw [h1, smul_smul]
    have : t * (-(1 - t) / t) = -(1 - t) := by field_simp [ne_of_gt ht0]
    rw [this]
  have hflip1 : x i₁ - q = (-(1 - u) / u) • (x i₃ - q) := by
    apply smul_right_injective _ (ne_of_gt hu0)
    dsimp only
    have h1 : u • (x i₁ - q) = (-(1 - u)) • (x i₃ - q) := by rw [hq_eq]; module
    rw [h1, smul_smul]
    have : u * (-(1 - u) / u) = -(1 - u) := by field_simp [ne_of_gt hu0]
    rw [this]
  have hpair_comm0 : ({i₂, i₀} : Set (Fin 4)) = {i₀, i₂} := Set.pair_comm i₂ i₀
  have hpair_comm1 : ({i₃, i₁} : Set (Fin 4)) = {i₁, i₃} := Set.pair_comm i₃ i₁
  rcases le_or_gt 0 (c 0) with hc0 | hc0 <;> rcases le_or_gt 0 (c 1) with hc1 | hc1
  · exact convex_quad_contradiction hC hxy h01.symm h21.symm h21 h23
      ht0 ht1 hu0 hu1 hc0 hc1 rfl hq_eq hd_comb
  · have hd' : y ({i₃, i₁} : Set (Fin 4)) - y ({i₀, i₂} : Set (Fin 4)) =
        c 0 • (x i₀ - q) + ((-c 1) * (1 - u) / u) • (x i₃ - q) := by
      rw [hpair_comm1, hd_comb, hflip1, smul_smul]
      congr 2; ring
    have hq' : q = (1 - u) • x i₃ + (1 - (1 - u)) • x i₁ := by rw [hq_eq]; module
    exact convex_quad_contradiction hC hxy h03.symm h23.symm h23 h21
      ht0 ht1 (by linarith) (by linarith) hc0
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hu0))
      rfl hq' hd'
  · have hd' : y ({i₁, i₃} : Set (Fin 4)) - y ({i₂, i₀} : Set (Fin 4)) =
        ((-c 0) * (1 - t) / t) • (x i₂ - q) + c 1 • (x i₁ - q) := by
      rw [hpair_comm0, hd_comb, hflip0, smul_smul]
      congr 2; ring
    have hq' : q = (1 - t) • x i₂ + (1 - (1 - t)) • x i₀ := by dsimp [q]; module
    exact convex_quad_contradiction hC hxy h21.symm h01.symm h01 h03
      (by linarith) (by linarith) hu0 hu1
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt ht0))
      hc1 hq' hq_eq hd'
  · have hd' : y ({i₃, i₁} : Set (Fin 4)) - y ({i₂, i₀} : Set (Fin 4)) =
        ((-c 0) * (1 - t) / t) • (x i₂ - q) + ((-c 1) * (1 - u) / u) • (x i₃ - q) := by
      rw [hpair_comm0, hpair_comm1, hd_comb, hflip0, hflip1, smul_smul, smul_smul]
      congr 1 <;> (congr 1; ring)
    have hq0' : q = (1 - t) • x i₂ + (1 - (1 - t)) • x i₀ := by dsimp [q]; module
    have hq1' : q = (1 - u) • x i₃ + (1 - (1 - u)) • x i₁ := by rw [hq_eq]; module
    exact convex_quad_contradiction hC hxy h23.symm h03.symm h03 h01
      (by linarith) (by linarith) (by linarith) (by linarith)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt ht0))
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hu0))
      hq0' hq1' hd'

/- ### Section 7: Unified constant bound `VC_n(C) ≤ 3` for all `n ≥ 1` -/

/-- For every `n ≥ 1`, every convex set in `Fin (n + 1) → ℝ` has additive `VC_n` dimension at most `3`. -/
lemma hasAddVCNDimAtMost_three_of_convex_rn_add_one {n : ℕ} (hn : n ≠ 0)
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C n 3 := by
  by_cases h1 : n = 1
  · subst h1
    rw [hasAddVCNDimAtMost_one]
    exact hasAddVCDimAtMost_three_of_convex_fin2 hC
  · have h2 : 2 ≤ n := by omega
    exact (hasAddVCNDimAtMost_two_of_convex_rn_add_one h2 hC).mono (by norm_num)

/-- For every `n ≥ 1`, every convex set in `EuclideanSpace ℝ (Fin (n + 1))` has additive `VC_n`
dimension at most `3`. -/
lemma hasAddVCNDimAtMost_three_of_convex_euclidean {n : ℕ} (hn : n ≠ 0)
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C n 3 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  exact hasAddVCNDimAtMost_of_addEquiv e.toAddEquiv
    (hasAddVCNDimAtMost_three_of_convex_rn_add_one hn (hC.linear_image e.toLinearMap))

/-- Exponential bound corollary with constant `c = 3` (since `3 ≤ 3^n` for all `n ≥ 1`). -/
lemma exists_exponential_bound_vcn_convex :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n (c ^ n) := by
  refine ⟨3, by norm_num, fun n hn C hC => ?_⟩
  refine (hasAddVCNDimAtMost_three_of_convex_rn_add_one (by omega) hC).mono ?_
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn

end VCDimConvexLib

