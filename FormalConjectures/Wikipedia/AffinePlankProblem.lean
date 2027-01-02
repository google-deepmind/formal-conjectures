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
# Bang's affine plank conjecture

In 1951, Thøger Bang solved Tarski's plank problem by showing that if a convex body
$K \subset \mathbb{R}^d$ is covered by finitely many planks (closed regions between parallel
hyperplanes), then the sum of the widths of the planks is at least the minimal width of $K$.
In the same paper [Ba51], Bang posed the stronger *affine plank conjecture* (also known as the
*affine plank problem*): the sum of the *relative widths* of the planks with respect to $K$ is at
least $1$, where the relative width of a plank with normal $u \neq 0$ is its width divided by the
width of $K$ in direction $u$.

Keith Ball [Bal91] proved the conjecture for centrally symmetric convex bodies. Bang [Ba53] proved
the case of two planks, and Akopyan, Karasev, and Petrov [AKP19] proved the case of planks with at
most two normal directions. The general conjecture remains open, even in $\mathbb{R}^2$ (for
example, for three planks covering a triangle).

*References:*
- [Wikipedia: Affine plank problem](https://en.wikipedia.org/wiki/Affine_plank_problem)
- [Ba51] T. Bang, *A solution of the "plank problem"*, Proc. Amer. Math. Soc. **2** (1951), 990–993.
- [Ba53] T. Bang, *Some remarks on the union of convex bodies*, Tolfte Skandinaviska
  Matematikerkongressen (Lund, 1953), 5–11.
- [Al68] R. Alexander, *A problem about lines and ovals*, Amer. Math. Monthly **75** (1968),
  482–487.
- [Bal91] K. Ball, *The plank problem for symmetric bodies*, Invent. Math. **104** (1991), 535–543.
- [AKP19] A. Akopyan, R. Karasev, and F. Petrov, *Bang's problem and symplectic invariants*,
  J. Symplectic Geom. **17** (2019), 1579–1611.
-/

@[expose] public section

namespace AffinePlankProblem

open MeasureTheory
open scoped Pointwise

/-- A *convex body* in $\mathbb{R}^d$ is a compact convex set with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- A *plank* (closed slab between two parallel hyperplanes) in $\mathbb{R}^d$, defined by
a nonzero normal vector `normal`, a real `center`, and a nonnegative `halfWidth`:
$$P = \{ x \in \mathbb{R}^d \mid |\langle x, u \rangle - c| \le h \}.$$ -/
structure Plank (d : ℕ) where
  normal : EuclideanSpace ℝ (Fin d)
  normal_ne_zero : normal ≠ 0
  center : ℝ
  halfWidth : ℝ
  halfWidth_nonneg : 0 ≤ halfWidth

/-- The subset of $\mathbb{R}^d$ covered by a plank. -/
def Plank.toSet {d : ℕ} (P : Plank d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | |inner ℝ x P.normal - P.center| ≤ P.halfWidth}

/-- The unnormalized directional width of a set $K \subset \mathbb{R}^d$ along a vector $u$:
$$w_K(u) = \sup_{x \in K} \langle x, u \rangle - \inf_{x \in K} \langle x, u \rangle.$$
When $\|u\| = 1$, this is the Euclidean distance between the two supporting hyperplanes of $K$
orthogonal to $u$. -/
noncomputable def directionalWidth {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun x => inner ℝ x u) '' K) - sInf ((fun x => inner ℝ x u) '' K)

/-- The *relative width* of a plank $P$ with respect to a set $K \subset \mathbb{R}^d$.
Because both numerator and denominator scale linearly in $\|P.\text{normal}\|$, this equals
the ratio of the Euclidean width of $P$ to the Euclidean width of $K$ in the normal direction
of $P$. -/
noncomputable def relativeWidth {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (P : Plank d) : ℝ :=
  (2 * P.halfWidth) / directionalWidth K P.normal

/--
**Bang's affine plank conjecture** (Bang, 1951):
If finitely many planks $P_1, \dots, P_m$ cover a convex body $K \subset \mathbb{R}^d$, then the
sum of their relative widths with respect to $K$ is at least $1$:
$$\sum_{i=1}^m \operatorname{rw}_K(P_i) \ge 1.$$
-/
@[category research open, AMS 52]
theorem bang_affine_plank_conjecture (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : IsConvexBody K) {ι : Type*} [Fintype ι] (P : ι → Plank d)
    (hcover : K ⊆ ⋃ i, (P i).toSet) :
    1 ≤ ∑ i, relativeWidth K (P i) := by
  sorry

/-- Every convex body has strictly positive directional width in every nonzero direction. -/
@[category API, AMS 52]
theorem directionalWidth_pos {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    0 < directionalWidth K u := by
  rcases hK with ⟨hcomp, _, x₀, hx₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set t : ℝ := r / (2 * ‖u‖)
  have ht : 0 < t := by positivity
  have hx_plus : x₀ + t • u ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp only [t]
    have h1 : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp
    linarith
  have hx_minus : x₀ - t • u ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
    dsimp only [t]
    have h1 : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp
    linarith
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x u) :=
    continuous_id.inner continuous_const
  have himg_comp : IsCompact ((fun x => inner ℝ x u) '' K) := hcomp.image hcont
  have hbdd_above : BddAbove ((fun x => inner ℝ x u) '' K) := himg_comp.bddAbove
  have hbdd_below : BddBelow ((fun x => inner ℝ x u) '' K) := himg_comp.bddBelow
  have hle_sup : inner ℝ (x₀ + t • u) u ≤ sSup ((fun x => inner ℝ x u) '' K) :=
    le_csSup hbdd_above ⟨x₀ + t • u, hx_plus, rfl⟩
  have hinf_le : sInf ((fun x => inner ℝ x u) '' K) ≤ inner ℝ (x₀ - t • u) u :=
    csInf_le hbdd_below ⟨x₀ - t • u, hx_minus, rfl⟩
  have hdiff : inner ℝ (x₀ + t • u) u - inner ℝ (x₀ - t • u) u = 2 * t * ‖u‖ ^ 2 := by
    rw [inner_add_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  have hpos : 0 < 2 * t * ‖u‖ ^ 2 := by positivity
  unfold directionalWidth
  linarith

/-- The relative width of any plank with respect to a convex body is nonnegative. -/
@[category API, AMS 52]
theorem relativeWidth_nonneg {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) (P : Plank d) :
    0 ≤ relativeWidth K P :=
  div_nonneg (by linarith [P.halfWidth_nonneg]) (directionalWidth_pos hK P.normal_ne_zero).le

/-- Sanity check: rescaling a plank's defining triple $(u, c, h)$ by a positive scalar $t > 0$
preserves both its point set and its relative width. -/
@[category test, AMS 52]
theorem relativeWidth_scale {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (P : Plank d)
    {t : ℝ} (ht : 0 < t) :
    let P' : Plank d :=
      { normal := t • P.normal
        normal_ne_zero := smul_ne_zero ht.ne' P.normal_ne_zero
        center := t * P.center
        halfWidth := t * P.halfWidth
        halfWidth_nonneg := mul_nonneg ht.le P.halfWidth_nonneg }
    P'.toSet = P.toSet ∧ relativeWidth K P' = relativeWidth K P := by
  intro P'
  constructor
  · ext x
    simp only [Plank.toSet, Set.mem_ofPred_eq, P', inner_smul_right]
    have h1 : t * inner ℝ x P.normal - t * P.center = t * (inner ℝ x P.normal - P.center) := by ring
    rw [h1, abs_mul, abs_of_pos ht]
    exact mul_le_mul_iff_right₀ ht
  · unfold relativeWidth directionalWidth
    have himg : (fun x => inner ℝ x (t • P.normal)) '' K =
        t • ((fun x => inner ℝ x P.normal) '' K) := by
      ext y
      simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, inner_smul_right]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨inner ℝ x P.normal, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    simp only [P']
    rw [himg, Real.sSup_smul_of_nonneg ht.le, Real.sInf_smul_of_nonneg ht.le]
    simp only [smul_eq_mul]
    have hnum : 2 * (t * P.halfWidth) = t * (2 * P.halfWidth) := by ring
    have hden : t * sSup ((fun x => inner ℝ x P.normal) '' K) -
        t * sInf ((fun x => inner ℝ x P.normal) '' K) =
        t * (sSup ((fun x => inner ℝ x P.normal) '' K) -
          sInf ((fun x => inner ℝ x P.normal) '' K)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ ht.ne']

/-- Sanity check ($m = 1$): if a single plank covers a convex body $K$, its relative width with
respect to $K$ is at least $1$. -/
@[category test, AMS 52]
theorem single_plank_cover {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) (P : Plank d) (hcover : K ⊆ P.toSet) :
    1 ≤ relativeWidth K P := by
  have hpos : 0 < directionalWidth K P.normal := directionalWidth_pos hK P.normal_ne_zero
  have hne : ((fun x => inner ℝ x P.normal) '' K).Nonempty := by
    rcases hK.2.2 with ⟨x₀, hx₀⟩
    exact ⟨inner ℝ x₀ P.normal, x₀, interior_subset hx₀, rfl⟩
  have hsup : sSup ((fun x => inner ℝ x P.normal) '' K) ≤ P.center + P.halfWidth := by
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    have hxP := hcover hx
    simp only [Plank.toSet, Set.mem_ofPred_eq, abs_le] at hxP
    linarith
  have hinf : P.center - P.halfWidth ≤ sInf ((fun x => inner ℝ x P.normal) '' K) := by
    apply le_csInf hne
    rintro _ ⟨x, hx, rfl⟩
    have hxP := hcover hx
    simp only [Plank.toSet, Set.mem_ofPred_eq, abs_le] at hxP
    linarith
  unfold relativeWidth
  rw [one_le_div hpos]
  unfold directionalWidth
  linarith

/-- Sanity check (parallel planks / $1$-dimensional case): if finitely many planks sharing the same
normal vector $u$ cover a convex body $K$, then the sum of their relative widths is at least $1$. -/
@[category test, AMS 52]
theorem parallel_planks_cover {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsConvexBody K) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    {ι : Type*} [Fintype ι] (P : ι → Plank d) (hpar : ∀ i, (P i).normal = u)
    (hcover : K ⊆ ⋃ i, (P i).toSet) :
    1 ≤ ∑ i, relativeWidth K (P i) := by
  have hpos : 0 < directionalWidth K u := directionalWidth_pos hK hu
  set S : Set ℝ := (fun x => inner ℝ x u) '' K
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x u) :=
    continuous_id.inner continuous_const
  have hS_comp : IsCompact S := hK.1.image hcont
  have hS_ne : S.Nonempty := by
    rcases hK.2.2 with ⟨x₀, hx₀⟩
    exact ⟨inner ℝ x₀ u, x₀, interior_subset hx₀, rfl⟩
  have hS_conn : IsConnected S :=
    ⟨hS_ne, hK.2.1.isPreconnected.image _ hcont.continuousOn⟩
  have hinf_mem : sInf S ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow
  have hsup_mem : sSup S ∈ S := hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove
  have hIcc_sub : Set.Icc (sInf S) (sSup S) ⊆ S :=
    hS_conn.Icc_subset hinf_mem hsup_mem
  have hIcc_cover : Set.Icc (sInf S) (sSup S) ⊆
      ⋃ i, Set.Icc ((P i).center - (P i).halfWidth) ((P i).center + (P i).halfWidth) := by
    intro y hy
    obtain ⟨x, hxK, rfl⟩ := hIcc_sub hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hxK)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [Plank.toSet, Set.mem_ofPred_eq, hpar i, abs_le] at hi
    exact ⟨by linarith, by linarith⟩
  have hvol_le : volume (Set.Icc (sInf S) (sSup S)) ≤
      ∑ i, volume (Set.Icc ((P i).center - (P i).halfWidth) ((P i).center + (P i).halfWidth)) :=
    (measure_mono hIcc_cover).trans (measure_iUnion_fintype_le volume _)
  rw [Real.volume_Icc] at hvol_le
  simp_rw [Real.volume_Icc] at hvol_le
  have hsum_eq : ∑ i, ENNReal.ofReal
      (((P i).center + (P i).halfWidth) - ((P i).center - (P i).halfWidth)) =
      ENNReal.ofReal (∑ i, 2 * (P i).halfWidth) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [(P i).halfWidth_nonneg])]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum_eq] at hvol_le
  have hw_le : directionalWidth K u ≤ ∑ i, 2 * (P i).halfWidth := by
    have h := (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun i _ => by linarith [(P i).halfWidth_nonneg])).mp hvol_le
    exact h
  have hsum_rw : ∑ i, relativeWidth K (P i) = (∑ i, 2 * (P i).halfWidth) / directionalWidth K u := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [relativeWidth, hpar i]
  rw [hsum_rw, one_le_div hpos]
  exact hw_le

end AffinePlankProblem
