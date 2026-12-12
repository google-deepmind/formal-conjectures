/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 1041

*Reference:* [erdosproblems.com/1041](https://www.erdosproblems.com/1041)
-/

@[expose] public section

open Polynomial MeasureTheory ENNReal Topology
open scoped ComplexOrder

namespace Erdos1041

section ComponentLemma

variable (n : ℕ) (f : ℂ[X]) (hn : n ≥ 2) (hnum : f.natDegree = n)
variable (h_monic : f.Monic)
variable (h : f.rootSet ℂ ⊆ Metric.ball 0 1)
include hn hnum h h_monic

/--
The length of a subset $s$ of $\mathbb{C}$ is defined to be its 1-dimensional
Hausdorff measure $\mathcal{H}^1(s)$.
-/
noncomputable def length (s : Set ℂ) : ℝ≥0∞ := μH[1] s

open scoped Classical in
/--
**Erdős–Herzog–Piranian Component Lemma** (Metric Properties of Polynomials, 1958):
If $f$ is a monic degree $n$ polynomial with all roots in the unit disk,
then some connected component
of $\{z \mid |f(z)| < 1\}$ contains at least two roots with multiplicity.

See p. 139, above Problem 5:
[EHP58] Erdős, P. and Herzog, F. and Piranian, G., _Metric properties of polynomials_.
  J. Analyse Math. (1958), 125-148.
-/
@[category research solved, AMS 32]
theorem exists_connected_component_contains_two_roots :
    ∃ C, C ⊆ {z | ‖f.eval z‖ < 1} ∧ IsConnected C ∧
      2 ≤ (f.roots.filter (· ∈ C)).card := by
  let U : Set ℂ := {z | ‖f.eval z‖ < 1}
  have hU_open : IsOpen U := isOpen_lt f.continuous.norm continuous_const
  have hf_ne : f ≠ 0 := h_monic.ne_zero
  -- Step 1: Find a critical point `w` of `f` with `‖f.eval w‖ < 1`.
  have hex_crit : ∃ w : ℂ, f.derivative.eval w = 0 ∧ ‖f.eval w‖ < 1 := by
    have hsplit : f.Splits := IsAlgClosed.splits f
    have hf_roots_card : f.roots.card = n := by
      rw [← hnum, hsplit.natDegree_eq_card_roots]
    have hroot_ball : ∀ z ∈ f.roots, ‖z‖ < 1 := by
      intro z hz
      have hz' : z ∈ f.rootSet ℂ := by
        rw [Polynomial.mem_rootSet_of_ne hf_ne]
        exact (Polynomial.mem_roots hf_ne).mp hz
      simpa [Metric.mem_ball, dist_zero_right] using h hz'
    by_cases hnd : f.roots.Nodup
    · have hf'_deg : f.derivative.natDegree = n - 1 := by
        rw [Polynomial.natDegree_derivative, hnum]
      have hf'_lc : f.derivative.leadingCoeff = (n : ℂ) := by
        rw [Polynomial.leadingCoeff, hf'_deg, Polynomial.coeff_derivative]
        have hsub : n - 1 + 1 = n := by omega
        have hfn : f.coeff n = 1 := by rw [← hnum]; exact h_monic.leadingCoeff
        rw [hsub, hfn, one_mul]
        norm_cast
      have hf'_ne : f.derivative ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hf'_lc
        exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hf'_lc.symm
      have hsplit' : f.derivative.Splits := IsAlgClosed.splits f.derivative
      have hf'_roots_card : f.derivative.roots.card = n - 1 := by
        rw [← hf'_deg, hsplit'.natDegree_eq_card_roots]
      let zL : List ℂ := f.roots.toList
      have hzL : (zL : Multiset ℂ) = f.roots := Multiset.coe_toList f.roots
      have hzL_len : zL.length = n := by
        rw [← Multiset.coe_card, hzL, hf_roots_card]
      let z : Fin n → ℂ := fun i => zL.get (i.cast hzL_len.symm)
      have hz_mem : ∀ i : Fin n, z i ∈ f.roots := fun i => by
        rw [← hzL]; exact List.get_mem zL _
      have hz_ball : ∀ i : Fin n, ‖z i‖ < 1 := fun i => hroot_ball (z i) (hz_mem i)
      have hf_eq : f = ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i)) := by
        have h1 := hsplit.eq_prod_roots_of_monic h_monic
        rw [← hzL, Multiset.map_coe, Multiset.prod_coe] at h1
        have h2 : List.ofFn (fun i : Fin n => Polynomial.X - Polynomial.C (z i)) =
            zL.map (fun a => Polynomial.X - Polynomial.C a) := by
          apply List.ext_getElem
          · simp [hzL_len]
          · intro k hk1 hk2; simp [z]
        rw [h1, ← h2, List.prod_ofFn]
      have hf'_eq : f.derivative =
          Polynomial.C (n : ℂ) * (f.derivative.roots.map fun a =>
            Polynomial.X - Polynomial.C a).prod := by
        have h1 := hsplit'.eq_prod_roots
        rwa [hf'_lc] at h1
      have hderiv_prod : ∀ s : Finset (Fin n),
          (∏ j ∈ s, (Polynomial.X - Polynomial.C (z j))).derivative =
            ∑ j ∈ s, ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih,
            Polynomial.derivative_X_sub_C, one_mul, Finset.sum_insert ha,
            Finset.erase_insert ha, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert
            (fun h => ha (Finset.mem_of_mem_erase h))]
      have hderiv_at : ∀ i : Fin n,
          f.derivative.eval (z i) = ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
        intro i
        conv_lhs => rw [hf_eq, hderiv_prod]
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
        · simp [Polynomial.eval_prod]
        · intro j _ hji
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩) (by simp)
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hprod_eval : ‖(f.derivative.roots.map fun w => f.eval w).prod‖ =
          (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) / (n : ℝ) ^ n := by
        have hLHS : (f.derivative.roots.map fun w => f.eval w).prod =
            ∏ i : Fin n, (f.derivative.roots.map fun w => w - z i).prod := by
          have : (f.derivative.roots.map fun w => f.eval w) =
              f.derivative.roots.map (fun w => ∏ i : Fin n, (w - z i)) := by
            congr 1; ext w; simp [hf_eq, Polynomial.eval_prod]
          rw [this, Multiset.prod_map_prod]
        have hfac : ∀ i : Fin n,
            (f.derivative.roots.map fun w => w - z i).prod =
              (-1 : ℂ) ^ (n - 1) * (f.derivative.eval (z i) / (n : ℂ)) := by
          intro i
          have hev : f.derivative.eval (z i) =
              (n : ℂ) * (f.derivative.roots.map fun w => z i - w).prod := by
            conv_lhs => rw [hf'_eq]
            simp [Polynomial.eval_multiset_prod]
          have hneg : (f.derivative.roots.map fun w => w - z i).prod =
              (-1 : ℂ) ^ (n - 1) * (f.derivative.roots.map fun w => z i - w).prod := by
            have h1 : (f.derivative.roots.map fun w => w - z i) =
                (f.derivative.roots.map fun w => (-1 : ℂ) * (z i - w)) := by
              congr 1; ext w; ring
            rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
              hf'_roots_card]
          rw [hneg, hev]
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
        rw [hLHS]
        simp_rw [hfac, hderiv_at, norm_prod, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul, norm_div, Complex.norm_natCast, Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, norm_prod]
      let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde z
      have hdet_sq : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ = ‖V.det‖ ^ 2 := by
        rw [Matrix.det_vandermonde, norm_prod, sq, ← Finset.prod_mul_distrib]
        have h1 : ∀ i : Fin n,
            ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ =
              (∏ j ∈ Finset.Ioi i, ‖z j - z i‖) * (∏ j ∈ Finset.Iio i, ‖z i - z j‖) := by
          intro i
          have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
            ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
              Finset.mem_Ioi, Finset.mem_Iio]; exact ne_iff_gt_or_lt
          rw [hunion, Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
            simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2; omega)]
          congr 1; refine Finset.prod_congr rfl fun j _ => norm_sub_rev (z i) (z j)
        simp_rw [h1, Finset.prod_mul_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_; rw [norm_prod]
        · rw [Finset.prod_comm']
          · refine Finset.prod_congr rfl fun i _ => ?_; rw [norm_prod]
          · intro i j; simp
      have hV_lt : ‖V.det‖ ^ 2 < (n : ℝ) ^ n := by
        let A : Matrix (Fin n) (Fin n) ℂ := V * V.conjTranspose
        have hpsd : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
        have hH : A.IsHermitian := hpsd.isHermitian
        have hdetA : A.det = ((‖V.det‖ ^ 2 : ℝ) : ℂ) := by
          rw [show A = V * V.conjTranspose from rfl, Matrix.det_mul, Matrix.det_conjTranspose,
            Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        have hdet_eig : ‖V.det‖ ^ 2 = ∏ i : Fin n, hH.eigenvalues i := by
          have h1 := hH.det_eq_prod_eigenvalues
          rw [hdetA] at h1
          have h2 := congrArg Complex.re h1
          simpa [← Complex.ofReal_pow, ← Complex.ofReal_prod] using h2
        have htr_eig : ∑ i : Fin n, hH.eigenvalues i < (n : ℝ) ^ 2 := by
          have htr := hH.trace_eq_sum_eigenvalues
          have htr_eq : ∑ i : Fin n, hH.eigenvalues i =
              ∑ i : Fin n, ∑ j : Fin n, ‖z i‖ ^ (2 * j.1) := by
            have hre := congrArg Complex.re htr
            have hre_sum : (∑ i : Fin n, (RCLike.ofReal (hH.eigenvalues i) : ℂ)).re =
                ∑ i : Fin n, hH.eigenvalues i := by
              rw [Complex.re_sum]; simp
            rw [← hre_sum, ← hre]
            simp only [Matrix.trace, Matrix.diag_apply, A, Matrix.mul_apply,
              Matrix.conjTranspose_apply, V, Matrix.vandermonde_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
              norm_pow, ← pow_mul, mul_comm]
          rw [htr_eq]
          have hrow : ∀ i : Fin n, ∑ j : Fin n, ‖z i‖ ^ (2 * j.1) < (n : ℝ) := by
            intro i
            have hlt1 : ‖z i‖ ^ (2 * 1) < 1 := by
              rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) (hz_ball i) (by decide)
            have hle : ∀ j : Fin n, ‖z i‖ ^ (2 * j.1) ≤ 1 := fun j =>
              pow_le_one₀ (norm_nonneg _) (hz_ball i).le
            calc ∑ j : Fin n, ‖z i‖ ^ (2 * j.1)
                < ∑ _j : Fin n, (1 : ℝ) :=
                  Finset.sum_lt_sum (fun j _ => hle j) ⟨⟨1, by omega⟩, Finset.mem_univ _, hlt1⟩
              _ = (n : ℝ) := by simp
          calc ∑ i : Fin n, ∑ j : Fin n, ‖z i‖ ^ (2 * j.1)
              < ∑ _i : Fin n, (n : ℝ) :=
                Finset.sum_lt_sum (fun i _ => (hrow i).le)
                  ⟨⟨0, by omega⟩, Finset.mem_univ _, hrow _⟩
            _ = (n : ℝ) ^ 2 := by simp [sq]
        have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
          (fun _ : Fin n => (1 : ℝ) / n) (fun i => hH.eigenvalues i)
          (fun _ _ => by positivity)
          (by simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)])
          (fun i _ => hpsd.eigenvalues_nonneg i)
        have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg
          (hpsd.eigenvalues_nonneg i) _) hamgm n
        have hLHS_pow : (∏ i : Fin n, hH.eigenvalues i ^ ((1 : ℝ) / n)) ^ n =
            ∏ i : Fin n, hH.eigenvalues i := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hpsd.eigenvalues_nonneg i),
            one_div_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one]
        have hRHS_lt : (∑ i : Fin n, (1 : ℝ) / n * hH.eigenvalues i) < (n : ℝ) := by
          rw [← Finset.mul_sum, one_div_mul_eq_div,
            div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n))]
          simpa [sq] using htr_eig
        rw [hdet_eig, ← hLHS_pow]
        exact lt_of_le_of_lt hpow (pow_lt_pow_left₀ hRHS_lt
          (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hpsd.eigenvalues_nonneg i))
          (by omega))
      have hprod_lt : ‖(f.derivative.roots.map fun w => f.eval w).prod‖ < 1 := by
        rw [hprod_eval, hdet_sq, div_lt_one (by positivity)]
        exact hV_lt
      by_contra hno; push Not at hno
      have hge1 : 1 ≤ ‖(f.derivative.roots.map fun w => f.eval w).prod‖ := by
        have hmp : ∀ s : Multiset ℂ, (∀ x ∈ s, 1 ≤ ‖x‖) → 1 ≤ ‖s.prod‖ := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro _; simp
          | @cons a s ih =>
            intro hs
            rw [Multiset.prod_cons, norm_mul]
            have h1 := hs a (Multiset.mem_cons_self a s)
            have h2 := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
            nlinarith
        refine hmp _ fun x hx => ?_
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
        exact hno w ((Polynomial.mem_roots hf'_ne).mp hw)
      linarith
    · rw [Multiset.nodup_iff_count_le_one] at hnd
      push Not at hnd
      obtain ⟨z₀, hz₀⟩ := hnd
      have hz₀_mem : z₀ ∈ f.roots := Multiset.count_pos.mp (by omega)
      have hz₀_root : f.eval z₀ = 0 := (Polynomial.mem_roots hf_ne).mp hz₀_mem
      have hz₀_deriv : f.derivative.eval z₀ = 0 := by
        have hdvd : (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ f :=
          (Polynomial.le_rootMultiplicity_iff hf_ne).mp (by rw [← Polynomial.count_roots]; omega)
        obtain ⟨q, rfl⟩ := hdvd
        simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
      exact ⟨z₀, hz₀_deriv, by simp [hz₀_root]⟩
  obtain ⟨w, hw_deriv, hw_U⟩ := hex_crit
  let C : Set ℂ := connectedComponentIn U w
  have hC_sub : C ⊆ U := connectedComponentIn_subset U w
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hw_U
  have hC_open : IsOpen C := hU_open.connectedComponentIn
  have hw_C : w ∈ C := mem_connectedComponentIn hw_U
  have hC_bdd : Bornology.IsBounded C := by
    have htend : Filter.Tendsto (fun z : ℂ => ‖f.eval z‖) (Filter.cocompact ℂ) Filter.atTop :=
      Polynomial.tendsto_norm_atTop f (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
        tendsto_norm_cocompact_atTop
    rw [Filter.tendsto_atTop] at htend
    obtain ⟨K, hK_comp, hK⟩ := Filter.mem_cocompact.mp (htend 1)
    have hU_sub : U ⊆ K := fun z hz => by
      by_contra hzK; exact not_le_of_gt hz (show 1 ≤ ‖f.eval z‖ from hK hzK)
    exact hK_comp.isBounded.subset (hC_sub.trans hU_sub)
  have hC_front : ∀ z ∈ frontier C, ‖f.eval z‖ = 1 := by
    intro z hz
    have hz_cl : z ∈ closure C := hz.1
    have hle : ‖f.eval z‖ ≤ 1 := by
      have : closure C ⊆ {z : ℂ | ‖f.eval z‖ ≤ 1} :=
        closure_minimal (hC_sub.trans fun x (hx : ‖f.eval x‖ < 1) => hx.le)
          (isClosed_le f.continuous.norm continuous_const)
      exact this hz_cl
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have hCz_open : IsOpen (connectedComponentIn U z) := hU_open.connectedComponentIn
    obtain ⟨y, hyCz, hyC⟩ := mem_closure_iff.mp hz_cl _ hCz_open (mem_connectedComponentIn hlt)
    have hyC' : y ∈ connectedComponentIn U w := hyC
    have hEq : connectedComponentIn U z = C :=
      (connectedComponentIn_eq hyCz).trans (connectedComponentIn_eq hyC').symm
    have hzC : z ∈ C := hEq ▸ mem_connectedComponentIn hlt
    exact hz.2 (by rwa [hC_open.interior_eq])
  refine ⟨C, hC_sub, hC_conn, ?_⟩
  by_contra hlt2; push Not at hlt2
  have hex_root : ∃ z₀ ∈ C, f.eval z₀ = 0 := by
    by_contra hno; push Not at hno
    have hne_cl : ∀ z ∈ closure C, f.eval z ≠ 0 := fun z hz => by
      by_cases hzC : z ∈ C
      · exact hno z hzC
      · have hzfr : z ∈ frontier C := ⟨hz, by rwa [hC_open.interior_eq]⟩
        intro h0; have := hC_front z hzfr; simp [h0] at this
    have hdiff : DiffContOnCl ℂ (fun z => (f.eval z)⁻¹) C :=
      ⟨fun z hz => (f.differentiableAt.inv (hno z hz)).differentiableWithinAt,
       fun z hz => (f.continuous.continuousAt.inv₀ (hne_cl z hz)).continuousWithinAt⟩
    have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le (C := 1) hC_bdd hdiff
      (fun z hz => by simp [hC_front z hz]) (subset_closure hw_C)
    have hfw0 : f.eval w ≠ 0 := hno w hw_C
    have hinv : ‖f.eval w‖⁻¹ ≤ 1 := by simpa [norm_inv] using hbound
    have hge1 : 1 ≤ ‖f.eval w‖ := (inv_le_one₀ (norm_pos_iff.mpr hfw0)).mp hinv
    linarith [hw_U]
  obtain ⟨z₀, hz₀_C, hz₀_root⟩ := hex_root
  have hz₀_mem : z₀ ∈ f.roots := (Polynomial.mem_roots hf_ne).mpr hz₀_root
  have hroots_eq : f.roots.filter (· ∈ C) = {z₀} := by
    have h1 : z₀ ∈ f.roots.filter (· ∈ C) := Multiset.mem_filter.mpr ⟨hz₀_mem, hz₀_C⟩
    have hcard1 : (f.roots.filter (· ∈ C)).card = 1 :=
      le_antisymm (by omega) (Multiset.card_pos.mpr fun h0 => by rw [h0] at h1; simp at h1)
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard1
    rw [hx] at h1; simp only [Multiset.mem_singleton] at h1; rw [hx, h1]
  have hz₀_unique : ∀ z ∈ C, f.eval z = 0 → z = z₀ := by
    intro z hz hzr
    have : z ∈ f.roots.filter (· ∈ C) :=
      Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hf_ne).mpr hzr, hz⟩
    rwa [hroots_eq, Multiset.mem_singleton] at this
  have hz₀_deriv : f.derivative.eval z₀ ≠ 0 := by
    intro h0
    have h2 : 2 ≤ f.rootMultiplicity z₀ := by
      have hdvd : (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ f := by
        obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀_root
        have hq0 : q.eval z₀ = 0 := by
          have := h0; simp [Polynomial.derivative_mul] at this; exact this
        obtain ⟨q', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
        exact ⟨q', by ring⟩
      exact (Polynomial.le_rootMultiplicity_iff hf_ne).mpr hdvd
    have hcnt : Multiset.count z₀ (f.roots.filter (· ∈ C)) = Multiset.count z₀ f.roots :=
      Multiset.count_filter_of_pos hz₀_C
    rw [hroots_eq, Multiset.count_singleton_self, Polynomial.count_roots] at hcnt
    omega
  let critC : Set ℂ := {z ∈ C | f.derivative.eval z = 0}
  have hcritC_fin : critC.Finite := by
    have hf'_ne : f.derivative ≠ 0 := fun h0 => by
      have := hz₀_deriv; simp [h0] at this
    exact (f.derivative.roots.toFinset.finite_toSet).subset fun z hz => by
      simp [Polynomial.mem_roots hf'_ne, hz.2]
  let F : Set ℂ := f.eval '' critC
  have hF_fin : F.Finite := hcritC_fin.image f.eval
  let D : Set ℂ := Metric.ball (0 : ℂ) 1 \ F
  have h0_D : (0 : ℂ) ∈ D := by
    refine ⟨by simp, ?_⟩
    rintro ⟨z, ⟨hzC, hz'⟩, hzr⟩
    exact hz₀_deriv (hz₀_unique z hzC hzr ▸ hz')
  have hD_conn : IsPreconnected D := by
    intro U₁ U₂ hU₁ hU₂ hsub ⟨a, haD, ha₁⟩ ⟨b, hbD, hb₂⟩
    have hpath : ∃ P : Set ℂ, P ⊆ D ∧ IsConnected P ∧ a ∈ P ∧ b ∈ P := by
      by_cases hab : a = b
      · exact ⟨{a}, Set.singleton_subset_iff.mpr haD, isConnected_singleton, rfl, hab.symm⟩
      · let m : ℂ := (a + b) / 2
        have hm_ball : m ∈ Metric.ball (0 : ℂ) 1 := by
          have := (convex_ball (0 : ℂ) 1) haD.1 hbD.1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
            (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
          convert this using 1; simp [m, Complex.real_smul]; ring
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hm_ball)
        let v : ℂ := Complex.I * (b - a)
        let c : ℝ → ℂ := fun s => m + (s : ℂ) * v
        let I : Set ℝ := Set.Ioo 0 (r / (‖v‖ + 1))
        have hI_inf : I.Infinite := Set.Ioo_infinite (div_pos hr_pos (by positivity))
        have hbad_fin :
            {s ∈ I | ∃ p ∈ F, p ∈ segment ℝ a (c s) ∨ p ∈ segment ℝ b (c s)}.Finite := by
          have hsub_u : {s ∈ I | ∃ p ∈ F, p ∈ segment ℝ a (c s) ∨ p ∈ segment ℝ b (c s)} ⊆
              ⋃ p ∈ F, ({s ∈ I | p ∈ segment ℝ a (c s)} ∪ {s ∈ I | p ∈ segment ℝ b (c s)}) := by
            intro s ⟨hsI, p, hpF, hseg⟩
            exact Set.mem_biUnion hpF (hseg.imp (fun h => ⟨hsI, h⟩) (fun h => ⟨hsI, h⟩))
          refine (hF_fin.biUnion fun p hpF => (Set.Finite.union ?_ ?_)).subset hsub_u
          · refine Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ => ?_
            obtain ⟨t₁, u₁, _, hu₁, htu₁, hp₁⟩ := hs₁.2
            obtain ⟨t₂, u₂, _, hu₂, htu₂, hp₂⟩ := hs₂.2
            have hu₁_pos : 0 < u₁ := by
              by_contra h0; have hu0 : u₁ = 0 := le_antisymm (not_lt.mp h0) hu₁
              have ht1 : t₁ = 1 := by linarith
              simp [ht1, hu0] at hp₁; exact haD.2 (hp₁ ▸ hpF)
            have hu₂_pos : 0 < u₂ := by
              by_contra h0; have hu0 : u₂ = 0 := le_antisymm (not_lt.mp h0) hu₂
              have ht2 : t₂ = 1 := by linarith
              simp [ht2, hu0] at hp₂; exact haD.2 (hp₂ ▸ hpF)
            have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
            have hdiv : ∀ (t u s : ℝ), t + u = 1 →
                (t • a + u • c s - a) / (b - a) = (u / 2 : ℝ) + (u * s : ℝ) * Complex.I := by
              intro t u s htu
              have ht_eq : (t : ℂ) = 1 - (u : ℂ) := by exact_mod_cast (by linarith : t = 1 - u)
              simp only [Complex.real_smul, c, m, v]; rw [ht_eq]
              field_simp [hba_ne]; push_cast; ring
            have heq := (hp₁ ▸ hdiv t₁ u₁ s₁ htu₁).symm.trans (hp₂ ▸ hdiv t₂ u₂ s₂ htu₂)
            have hre := congrArg Complex.re heq
            have him := congrArg Complex.im heq
            simp at hre him
            have hu_eq : u₁ = u₂ := by linarith
            rw [hu_eq] at him; exact mul_left_cancel₀ hu₂_pos.ne' him
          · refine Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ => ?_
            obtain ⟨t₁, u₁, _, hu₁, htu₁, hp₁⟩ := hs₁.2
            obtain ⟨t₂, u₂, _, hu₂, htu₂, hp₂⟩ := hs₂.2
            have hu₁_pos : 0 < u₁ := by
              by_contra h0; have hu0 : u₁ = 0 := le_antisymm (not_lt.mp h0) hu₁
              have ht1 : t₁ = 1 := by linarith
              simp [ht1, hu0] at hp₁; exact hbD.2 (hp₁ ▸ hpF)
            have hu₂_pos : 0 < u₂ := by
              by_contra h0; have hu0 : u₂ = 0 := le_antisymm (not_lt.mp h0) hu₂
              have ht2 : t₂ = 1 := by linarith
              simp [ht2, hu0] at hp₂; exact hbD.2 (hp₂ ▸ hpF)
            have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
            have hdiv : ∀ (t u s : ℝ), t + u = 1 →
                (t • b + u • c s - b) / (b - a) = (-(u / 2) : ℝ) + (u * s : ℝ) * Complex.I := by
              intro t u s htu
              have ht_eq : (t : ℂ) = 1 - (u : ℂ) := by exact_mod_cast (by linarith : t = 1 - u)
              simp only [Complex.real_smul, c, m, v]; rw [ht_eq]
              field_simp [hba_ne]; push_cast; ring
            have heq := (hp₁ ▸ hdiv t₁ u₁ s₁ htu₁).symm.trans (hp₂ ▸ hdiv t₂ u₂ s₂ htu₂)
            have hre := congrArg Complex.re heq
            have him := congrArg Complex.im heq
            simp at hre him
            have hu_eq : u₁ = u₂ := by linarith
            rw [hu_eq] at him; exact mul_left_cancel₀ hu₂_pos.ne' him
        obtain ⟨s, hsI, hs_good⟩ := (hI_inf.sdiff hbad_fin).nonempty
        have hc_ball : c s ∈ Metric.ball (0 : ℂ) 1 := by
          apply hr_sub
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hsI.1.le]
          have : s * ‖v‖ < (r / (‖v‖ + 1)) * (‖v‖ + 1) := by
            have h1 : s < r / (‖v‖ + 1) := hsI.2
            have h2 : ‖v‖ < ‖v‖ + 1 := lt_add_one _
            nlinarith [hsI.1, norm_nonneg v]
          rwa [div_mul_cancel₀ _ (by positivity)] at this
        refine ⟨segment ℝ a (c s) ∪ segment ℝ b (c s), ?_, ?_,
          Or.inl (left_mem_segment ℝ a (c s)), Or.inr (left_mem_segment ℝ b (c s))⟩
        · rintro x (hx | hx)
          · exact ⟨(convex_ball (0 : ℂ) 1).segment_subset haD.1 hc_ball hx,
              fun hxF => hs_good ⟨hsI, x, hxF, Or.inl hx⟩⟩
          · exact ⟨(convex_ball (0 : ℂ) 1).segment_subset hbD.1 hc_ball hx,
              fun hxF => hs_good ⟨hsI, x, hxF, Or.inr hx⟩⟩
        · exact IsConnected.union ⟨c s, right_mem_segment ℝ a (c s), right_mem_segment ℝ b (c s)⟩
            ((convex_segment a (c s)).isConnected ⟨c s, right_mem_segment ℝ a (c s)⟩)
            ((convex_segment b (c s)).isConnected ⟨c s, right_mem_segment ℝ b (c s)⟩)
    obtain ⟨P, hPD, hP_conn, haP, hbP⟩ := hpath
    obtain ⟨x, hxP, hx1, hx2⟩ := hP_conn.isPreconnected U₁ U₂ hU₁ hU₂ (hPD.trans hsub)
      ⟨a, haP, ha₁⟩ ⟨b, hbP, hb₂⟩
    exact ⟨x, hPD hxP, hx1, hx2⟩
  let pre : ℂ → Set ℂ := fun a => {z ∈ C | f.eval z = a}
  have hpre_fin : ∀ a : ℂ, (pre a).Finite := fun a => by
    have hpa : f - Polynomial.C a ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_zero, hnum] at hdeg
      omega
    exact ((f - Polynomial.C a).roots.toFinset.finite_toSet).subset fun z hz => by
      simp [Polynomial.mem_roots hpa, hz.2]
  have hloc_const : IsLocallyConstant (fun a : D => (pre a.1).ncard) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨a₀, ha₀D⟩
    let S := (hpre_fin a₀).toFinset
    have hS_deriv : ∀ z ∈ S, f.derivative.eval z ≠ 0 := fun z hz h0 => by
      have hz' : z ∈ pre a₀ := (hpre_fin a₀).mem_toFinset.mp hz
      exact ha₀D.2 ⟨z, ⟨hz'.1, h0⟩, hz'.2⟩
    have hex_loc : ∀ z ∈ S, ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ z ∈ V ∧ a₀ ∈ W ∧ V ⊆ C ∧
        Set.BijOn f.eval V W := by
      intro z hz
      have hz' : z ∈ pre a₀ := (hpre_fin a₀).mem_toFinset.mp hz
      have hsd : HasStrictDerivAt (fun x => f.eval x) (f.derivative.eval z) z :=
        f.hasStrictDerivAt z
      let e := (hsd.hasStrictFDerivAt_equiv (hS_deriv z hz)).toOpenPartialHomeomorph
        (fun x => f.eval x)
      have hz_src : z ∈ e.source :=
        (hsd.hasStrictFDerivAt_equiv (hS_deriv z hz)).mem_toOpenPartialHomeomorph_source
      let V₀ := e.source ∩ C
      have hV₀_open : IsOpen V₀ := e.open_source.inter hC_open
      have hz_V₀ : z ∈ V₀ := ⟨hz_src, hz'.1⟩
      let W := e '' V₀
      have hW_open : IsOpen W := e.isOpen_image_of_subset_source hV₀_open Set.inter_subset_left
      have ha₀_W : a₀ ∈ W := ⟨z, hz_V₀, hz'.2⟩
      refine ⟨V₀, W, hV₀_open, hW_open, hz_V₀, ha₀_W, Set.inter_subset_right, ?_⟩
      exact ⟨fun x hx => ⟨x, hx, rfl⟩, e.injOn.mono Set.inter_subset_left,
        fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, hx, rfl⟩⟩
    choose V W hV_open hW_open hzV ha₀W hVC hBij using hex_loc
    have hdisj_r : ∃ δ > 0, ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
        Disjoint (Metric.ball z₁ δ) (Metric.ball z₂ δ) := by
      let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
      by_cases hp : pairs.Nonempty
      · let d := pairs.inf' hp fun p => dist p.1 p.2
        have hd_pos : 0 < d := (Finset.lt_inf'_iff hp).mpr fun p hp' =>
          dist_pos.mpr (Finset.mem_filter.mp hp').2
        refine ⟨d / 2, by linarith, fun z₁ hz₁ z₂ hz₂ hne => Metric.ball_disjoint_ball ?_⟩
        have hmem : (z₁, z₂) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩
        have hle : d ≤ dist z₁ z₂ := Finset.inf'_le (fun p : ℂ × ℂ => dist p.1 p.2) hmem
        linarith
      · refine ⟨1, zero_lt_one, fun z₁ hz₁ z₂ hz₂ hne => ?_⟩
        have hmem : (z₁, z₂) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩
        exact absurd ⟨(z₁, z₂), hmem⟩ hp
    obtain ⟨δ, hδ_pos, hδ_disj⟩ := hdisj_r
    let V' : ℂ → Set ℂ := fun z => if hz : z ∈ S then V z hz ∩ Metric.ball z δ else ∅
    let W' : ℂ → Set ℂ := fun z => f.eval '' V' z
    have hV'_eq : ∀ z (hz : z ∈ S), V' z = V z hz ∩ Metric.ball z δ := fun z hz => dif_pos hz
    have hV'_open : ∀ z, IsOpen (V' z) := fun z => by
      by_cases hz : z ∈ S
      · rw [hV'_eq z hz]; exact (hV_open z hz).inter Metric.isOpen_ball
      · simp [V', hz]
    have hW'_open : ∀ z, IsOpen (W' z) := fun z =>
      (Polynomial.isOpenQuotientMap_eval f (by rw [hnum]; omega)).isOpenMap _ (hV'_open z)
    have ha₀_W' : ∀ z ∈ (S : Set ℂ), a₀ ∈ W' z := fun z hz => by
      have hzS : z ∈ S := hz
      exact ⟨z, by rw [hV'_eq z hzS]; exact ⟨hzV z hzS, Metric.mem_ball_self hδ_pos⟩,
        ((hpre_fin a₀).mem_toFinset.mp hzS).2⟩
    let K : Set ℂ := closure C \ ⋃ z ∈ (S : Set ℂ), V' z
    have hK_comp : IsCompact K := by
      have hcl_comp : IsCompact (closure C) :=
        Metric.isCompact_of_isClosed_isBounded isClosed_closure hC_bdd.closure
      exact hcl_comp.diff (isOpen_biUnion fun z _ => hV'_open z)
    have ha₀_notK : a₀ ∉ f.eval '' K := by
      rintro ⟨x, ⟨hxcl, hxnot⟩, rfl⟩
      by_cases hxC : x ∈ C
      · have hxS : x ∈ S := (hpre_fin (f.eval x)).mem_toFinset.mpr ⟨hxC, rfl⟩
        exact hxnot (Set.mem_biUnion hxS (by
          rw [hV'_eq x hxS]; exact ⟨hzV x hxS, Metric.mem_ball_self hδ_pos⟩))
      · have hxfr : x ∈ frontier C := ⟨hxcl, by rwa [hC_open.interior_eq]⟩
        have h1 := hC_front x hxfr
        have h2 : ‖f.eval x‖ < 1 := by simpa [Metric.mem_ball] using ha₀D.1
        linarith
    let Ω : Set ℂ := (⋂ z ∈ (S : Set ℂ), W' z) \ f.eval '' K
    have hΩ_open : IsOpen Ω :=
      (S.finite_toSet.isOpen_biInter fun z _ => hW'_open z).sdiff
        (hK_comp.image f.continuous).isClosed
    have ha₀_Ω : a₀ ∈ Ω := ⟨Set.mem_biInter ha₀_W', ha₀_notK⟩
    filter_upwards [continuous_subtype_val.continuousAt (hΩ_open.mem_nhds ha₀_Ω)] with ⟨a, haD⟩ haΩ
    have hcard_a0 : (pre a₀).ncard = S.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext z; exact ((hpre_fin a₀).mem_toFinset).symm
    rw [hcard_a0]
    have hex_u : ∀ z (hz : z ∈ S), ∃! x, x ∈ V' z ∧ f.eval x = a := by
      intro z hz
      obtain ⟨x, hxV', hfx⟩ := Set.mem_iInter₂.mp haΩ.1 z hz
      refine ⟨x, ⟨hxV', hfx⟩, fun y ⟨hyV', hfy⟩ => ?_⟩
      rw [hV'_eq z hz] at hxV' hyV'
      exact (hBij z hz).2.1 hyV'.1 hxV'.1 (hfy.trans hfx.symm)
    have hpre_eq : pre a = ⋃ z ∈ (S : Set ℂ), {x ∈ V' z | f.eval x = a} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, pre]
      constructor
      · intro ⟨hxC, hfx⟩
        by_contra hnot; push Not at hnot
        have hxK : x ∈ K := ⟨subset_closure hxC, fun hxU => by
          obtain ⟨z, hz, hxV'⟩ := Set.mem_iUnion₂.mp hxU
          exact hnot z hz hxV' hfx⟩
        exact haΩ.2 ⟨x, hxK, hfx⟩
      · rintro ⟨z, hz, hxV', hfx⟩
        rw [hV'_eq z hz] at hxV'
        exact ⟨hVC z hz hxV'.1, hfx⟩
    choose g hg hguniq using hex_u
    have hpre_img : pre a = (S.attach.image fun p => g p.1 p.2 : Finset ℂ) := by
      rw [hpre_eq]; ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨z, hz, hxV', hfx⟩; exact ⟨z, hz, (hguniq z hz x ⟨hxV', hfx⟩).symm⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hg z hz).1, (hg z hz).2⟩
    rw [hpre_img, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    ext
    by_contra hne
    have h1 := (hg z₁ hz₁).1; rw [hV'_eq z₁ hz₁] at h1
    have h2 := (hg z₂ hz₂).1; rw [hV'_eq z₂ hz₂] at h2
    have heq' : g z₁ hz₁ = g z₂ hz₂ := heq
    exact Set.disjoint_left.mp (hδ_disj z₁ hz₁ z₂ hz₂ hne) h1.2 (heq' ▸ h2.2)
  have hcard_one : ∀ a ∈ D, (pre a).ncard = 1 := by
    intro a haD
    have : PreconnectedSpace D := Subtype.preconnectedSpace hD_conn
    have heq := hloc_const.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ ⟨a, haD⟩)
      (Set.mem_univ ⟨0, h0_D⟩)
    have h0_card : (pre 0).ncard = 1 := by
      have : pre 0 = {z₀} := by
        ext z; exact ⟨fun ⟨hzC, hzr⟩ => hz₀_unique z hzC hzr,
          fun h => h ▸ ⟨hz₀_C, hz₀_root⟩⟩
      rw [this, Set.ncard_singleton]
    exact heq.trans h0_card
  have hex_uniq : ∀ a ∈ D, ∃! z ∈ C, f.eval z = a := fun a haD => by
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hcard_one a haD)
    refine ⟨z, ?_, fun y hy => ?_⟩
    · have : z ∈ pre a := by rw [hz]; exact Set.mem_singleton z
      exact this
    · have : y ∈ pre a := hy
      rwa [hz, Set.mem_singleton_iff] at this
  let g : ℂ → ℂ := fun a => if ha : a ∈ D then (hex_uniq a ha).choose else 0
  have hg_mem : ∀ a ∈ D, g a ∈ C ∧ f.eval (g a) = a := fun a ha => by
    simp only [g, dif_pos ha]; exact (hex_uniq a ha).choose_spec.1
  have hg_uniq : ∀ a ∈ D, ∀ z ∈ C, f.eval z = a → g a = z := fun a ha z hzC hfz => by
    simp only [g, dif_pos ha]; exact ((hex_uniq a ha).choose_spec.2 z ⟨hzC, hfz⟩).symm
  have hg_diff : DifferentiableOn ℂ g D := by
    intro a₀ ha₀D
    obtain ⟨hzC, hfz⟩ := hg_mem a₀ ha₀D
    have hderiv : f.derivative.eval (g a₀) ≠ 0 := fun h0 =>
      ha₀D.2 ⟨g a₀, ⟨hzC, h0⟩, hfz⟩
    have hsd : HasStrictDerivAt (fun x => f.eval x) (f.derivative.eval (g a₀)) (g a₀) :=
      f.hasStrictDerivAt (g a₀)
    let e := (hsd.hasStrictFDerivAt_equiv hderiv).toOpenPartialHomeomorph (fun x => f.eval x)
    have hmem_src : g a₀ ∈ e.source :=
      (hsd.hasStrictFDerivAt_equiv hderiv).mem_toOpenPartialHomeomorph_source
    have hmem_tgt : a₀ ∈ e.target := hfz ▸ e.map_source hmem_src
    have hD_open : IsOpen D := Metric.isOpen_ball.sdiff hF_fin.isClosed
    let W := (e.target ∩ e.symm ⁻¹' C) ∩ D
    have hW_open : IsOpen W :=
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target hC_open).inter hD_open
    have ha₀_W : a₀ ∈ W := ⟨⟨hmem_tgt, by
      show e.symm a₀ ∈ C
      have he_at : e (g a₀) = f.eval (g a₀) := rfl
      rw [← hfz, ← he_at, e.left_inv hmem_src]; exact hzC⟩, ha₀D⟩
    have hsymm_diff : DifferentiableAt ℂ e.symm a₀ := by
      have h1 := hsd.to_localInverse (hf' := hderiv)
      rw [hfz] at h1
      exact h1.hasDerivAt.differentiableAt
    have heq_ev : g =ᶠ[𝓝 a₀] e.symm := by
      filter_upwards [hW_open.mem_nhds ha₀_W] with a haW
      exact hg_uniq a haW.2 (e.symm a) haW.1.2 (e.right_inv haW.1.1)
    exact (hsymm_diff.congr_of_eventuallyEq heq_ev).differentiableWithinAt
  let aw : ℂ := f.eval w
  have haw_ball : aw ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hw_U
  have hF_iso : ∃ r > 0, Metric.ball aw r ⊆ Metric.ball (0 : ℂ) 1 ∧
      Metric.ball aw r \ {aw} ⊆ D := by
    have hopen : IsOpen (Metric.ball (0 : ℂ) 1 \ (F \ {aw})) :=
      Metric.isOpen_ball.sdiff (hF_fin.subset Set.sdiff_subset).isClosed
    have hmem : aw ∈ Metric.ball (0 : ℂ) 1 \ (F \ {aw}) := ⟨haw_ball, fun h => h.2 rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
    refine ⟨r, hr_pos, fun x hx => (hr_sub hx).1, fun x ⟨hx, hxne⟩ => ?_⟩
    refine ⟨(hr_sub hx).1, fun hxF => (hr_sub hx).2 ⟨hxF, hxne⟩⟩
  obtain ⟨r, hr_pos, _, hr_D⟩ := hF_iso
  let gExt : ℂ → ℂ := Function.update g aw (Filter.limUnder (𝓝[≠] aw) g)
  have hgExt_diff : DifferentiableOn ℂ gExt (Metric.ball aw r) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds aw hr_pos)
      (hg_diff.mono hr_D) ?_
    obtain ⟨M, hM⟩ := hC_bdd.subset_closedBall (0 : ℂ)
    refine ⟨M, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hM (hg_mem a (hr_D ha)).1
  have hgExt_at : DifferentiableAt ℂ gExt aw :=
    hgExt_diff.differentiableAt (Metric.ball_mem_nhds aw hr_pos)
  have hfgExt : ∀ a ∈ Metric.ball aw r, f.eval (gExt a) = a := by
    intro a ha
    by_cases ha_eq : a = aw
    · subst ha_eq
      have htend : Filter.Tendsto (fun x => f.eval (gExt x) - x) (𝓝[≠] aw)
          (𝓝 (f.eval (gExt aw) - aw)) :=
        ((f.continuous.continuousAt.comp hgExt_at.continuousAt).sub
          continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Filter.Tendsto (fun x => f.eval (gExt x) - x) (𝓝[≠] aw) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds aw hr_pos)] with x hxne hxball
        have hxD : x ∈ D := hr_D ⟨hxball, hxne⟩
        simp [gExt, Function.update_of_ne hxne, (hg_mem x hxD).2]
      exact sub_eq_zero.mp (tendsto_nhds_unique htend h0)
    · simp [gExt, Function.update_of_ne ha_eq, (hg_mem a (hr_D ⟨ha, ha_eq⟩)).2]
  have hgExt_aw : gExt aw = w := by
    have hpre_aw_fin : {z : ℂ | f.eval z = aw}.Finite := by
      have hpa : f - Polynomial.C aw ≠ 0 := by
        intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_zero, hnum] at hdeg
        omega
      exact ((f - Polynomial.C aw).roots.toFinset.finite_toSet).subset fun z hz => by
        simp [Polynomial.mem_roots hpa, sub_eq_zero.mpr hz]
    have hV_nhds : C ∩ f.eval ⁻¹' Metric.ball aw r ∈ 𝓝 w :=
      (hC_open.inter (Metric.isOpen_ball.preimage f.continuous)).mem_nhds
        ⟨hw_C, Metric.mem_ball_self hr_pos⟩
    have hf_cont_w : ContinuousAt (fun z : ℂ => f.eval z) w := f.continuous.continuousAt
    have htend1 : Filter.Tendsto (fun z => gExt (f.eval z)) (𝓝[≠] w) (𝓝 (gExt aw)) :=
      (hgExt_at.continuousAt.comp (f := fun z : ℂ => f.eval z) hf_cont_w).tendsto.mono_left
        nhdsWithin_le_nhds
    have htend2 : Filter.Tendsto (fun z => gExt (f.eval z)) (𝓝[≠] w) (𝓝 w) := by
      refine (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have hfin_nhds : ({z : ℂ | f.eval z = aw} \ {w})ᶜ ∈ 𝓝 w :=
        (hpre_aw_fin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hV_nhds,
        nhdsWithin_le_nhds hfin_nhds] with z hzne hzV hznot
      have hfz_ne : f.eval z ≠ aw := fun h => hznot ⟨h, hzne⟩
      have hfz_D : f.eval z ∈ D := hr_D ⟨hzV.2, hfz_ne⟩
      simp [gExt, Function.update_of_ne hfz_ne, hg_uniq (f.eval z) hfz_D z hzV.1 rfl]
    exact tendsto_nhds_unique htend1 htend2
  have hcomp : HasDerivAt (fun a => f.eval (gExt a)) (f.derivative.eval w * deriv gExt aw) aw := by
    have h1 : HasDerivAt (fun x => f.eval x) (f.derivative.eval (gExt aw)) (gExt aw) :=
      f.hasDerivAt (gExt aw)
    have h2 := h1.comp aw hgExt_at.hasDerivAt
    rwa [hgExt_aw] at h2
  have hid : HasDerivAt (fun a => f.eval (gExt a)) 1 aw :=
    (hasDerivAt_id aw).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds aw hr_pos) fun a ha => hfgExt a ha)
  have h10 : f.derivative.eval w * deriv gExt aw = 1 := hcomp.unique hid
  rw [hw_deriv, zero_mul] at h10
  exact zero_ne_one h10

end ComponentLemma

set_option linter.style.formal_proof_palomar false in
/--
Let
$$ f(z) = \prod_{i=1}^{n} (z - z_i) \in \mathbb{C}[x] $$
with $|z_i| < 1$ for all $i$.

Conjecture: Must there always exist a path of length less than 2 in
$$ \{ z \in \mathbb{C} \mid |f(z)| < 1 \} $$
which connects two of the roots of $f$?

The answer is negative. ani gave a counterexample of degree seven on the
[Erdős problems forum](https://www.erdosproblems.com/forum/thread/1041) on 7 September 2026.
The linked formalisation proves, for the member $s = 10^{-6}$ of ani's family, that every
connected subset of $\{ z \mid |f(z)| < 1 \}$ containing two distinct roots has
one-dimensional Hausdorff measure greater than $2$.
-/
@[category research solved, question, AMS 32, formal_proof using lean4 at
  "https://github.com/wcook04/plectis-erdos-lean/blob/587c48f213106c20ba2cdf3d585700c1394fc44f/verification/FC1041HausdorffCounterexample/lean/ErdosProblems/Erdos1041/Counterexample/HausdorffLength.lean#L449-L454"]
theorem erdos_1041 :
    ¬ ∀ (n : ℕ) (f : ℂ[X]), n ≥ 2 → f.natDegree = n → f.Monic →
      f.rootSet ℂ ⊆ Metric.ball 0 1 →
      ∃ (z₁ z₂ : ℂ) (h : ({z₁, z₂} : Multiset ℂ) ≤ f.roots) (γ : Path z₁ z₂),
        Set.range γ ⊆ { z : ℂ | ‖f.eval z‖ < 1 } ∧ length (Set.range γ) < 2 := by
  sorry

end Erdos1041
