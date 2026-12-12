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
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Petersen
meta import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue
meta import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Testing Graph Invariants

This file contains tests for graph invariants on 5 specific concrete graphs:
1. `HouseGraph`: A graph on 5 vertices.
2. `K4`: The complete graph on 4 vertices.
3. `PetersenGraph`: The Petersen graph on 10 vertices.
4. `C6`: The cycle graph on 6 vertices.
5. `Star5`: The star graph with 5 leaves (6 vertices total).

Tests cover:
independence_number, dominationNumber, average_distance, diameter, radius,
girth, order, size, szeged_index, wiener_index, min_degree, max_degree,
average_degree, matching_number, residue, annihilation_number, cvetkovic.
-/

@[expose] public section

open SimpleGraph

namespace WrittenOnTheWallII.Test


-- Bridge theorems for Sym2/edist-based invariants:
-- All 6 (indep_num, dom_num, dist, wiener, avg_dist, szeged) are proved in
-- FormalConjecturesForMathlib/.../Invariants.lean and exported via that module.

/-  ### Graph Definitions -/

/-- House Graph: Square 0-1-2-3-0 with roof 4 connected to 2,3. -/
abbrev HouseGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {
    s(0, 1), s(1, 2), s(2, 3), s(3, 0),
    s(2, 4), s(3, 4)
  }

/-- K4: Complete graph on 4 vertices. -/
abbrev K4 : SimpleGraph (Fin 4) := completeGraph (Fin 4)

/-- Petersen Graph on 10 vertices (the Kneser graph `K(5,2)` from
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Petersen`). -/
abbrev PetersenGraph : SimpleGraph PetersenVertex := petersenGraph

/-- C6: Cycle graph on 6 vertices. -/
abbrev C6 : SimpleGraph (Fin 6) := cycleGraph 6

/-- Star5: Star graph with center 0 and 5 leaves. -/
abbrev Star5 : SimpleGraph (Fin 1 ⊕ Fin 5) := completeBipartiteGraph (Fin 1) (Fin 5)

instance : DecidableRel Star5.Adj := by unfold Star5 completeBipartiteGraph; infer_instance

/-  ### Spectral Helpers for Cvetković Bound Tests -/

@[category API, AMS 5]
private lemma adjMatrix_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

@[category API, AMS 5]
private lemma adjMatrix_map_int {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    RingHom.mapMatrix (Int.castRingHom ℝ) (G.adjMatrix ℤ) = G.adjMatrix ℝ := by
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

@[category API, AMS 5]
private lemma trace_pow_eq_sum_eigenvalues {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, hA.eigenvalues i ^ k := by
  have hspec := congrArg (· ^ k) hA.spectral_theorem
  rw [← map_pow, Matrix.diagonal_pow] at hspec
  rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal]
  rfl

@[category API, AMS 5]
private lemma sum_eigenvalues_pow_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (t : ℤ)
    (ht : ((G.adjMatrix ℤ) ^ k).trace = t) :
    ∑ i, (adjMatrix_isHermitian G).eigenvalues i ^ k = (t : ℝ) := by
  rw [← trace_pow_eq_sum_eigenvalues (adjMatrix_isHermitian G) k, ← adjMatrix_map_int G,
    ← map_pow, RingHom.mapMatrix_apply]
  simpa [Matrix.trace, Matrix.diag] using congrArg (Int.cast : ℤ → ℝ) ht

@[category API, AMS 5]
private lemma aeval_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i => p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Matrix.diagonal_add]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Matrix.diagonal_pow, Polynomial.eval_monomial]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.algebraMap_eq_diagonal, mul_comm]

@[category API, AMS 5]
private lemma eval_eigenvalues_eq_zero_of_aeval {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (p : Polynomial ℝ) (hp : Polynomial.aeval A p = 0)
    (i : α) : p.eval (hA.eigenvalues i) = 0 := by
  let φ :=
    (Unitary.conjStarAlgAut ℝ (Matrix α α ℝ) hA.eigenvectorUnitary).toAlgEquiv.toAlgHom
  have hφ : Polynomial.aeval (φ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))) p = 0 :=
    hA.spectral_theorem ▸ hp
  rw [Polynomial.aeval_algHom_apply] at hφ
  have hD : Polynomial.aeval (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) p = 0 :=
    (Unitary.conjStarAlgAut ℝ (Matrix α α ℝ) hA.eigenvectorUnitary).injective
      (by rw [map_zero]; exact hφ)
  rw [aeval_diagonal] at hD
  simpa using congrFun (congrFun hD i) i

@[category API, AMS 5]
private lemma sum_pow_eq_sum_card_filter {α : Type*} [Fintype α] (f : α → ℝ)
    (S : Finset ℝ) (hS : ∀ i, f i ∈ S) (k : ℕ) :
    ∑ i, f i ^ k = ∑ x ∈ S, ((Finset.univ.filter fun i => f i = x).card : ℝ) * x ^ k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S) (fun i _ => hS i)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]]
  simp [Finset.sum_const, nsmul_eq_mul]

@[category API, AMS 5]
private lemma cvetkovic_of_spectrum {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset ℝ)
    (hS : ∀ i, (adjMatrix_isHermitian G).eigenvalues i ∈ S) :
    let hA := adjMatrix_isHermitian G
    cvetkovic G =
      (∑ x ∈ S.filter (0 = ·), (Finset.univ.filter fun i => hA.eigenvalues i = x).card) +
      min (∑ x ∈ S.filter (0 < ·), (Finset.univ.filter fun i => hA.eigenvalues i = x).card)
          (∑ x ∈ S.filter (· < 0),
            (Finset.univ.filter fun i => hA.eigenvalues i = x).card) := by
  classical
  intro hA
  have hroots : (G.adjMatrix ℝ).charpoly.roots = Finset.univ.val.map hA.eigenvalues := by
    rw [hA.charpoly_eq, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hcnt : ∀ (P : ℝ → Prop) [DecidablePred P],
      (G.adjMatrix ℝ).charpoly.roots.countP P =
        ∑ x ∈ S.filter P, (Finset.univ.filter fun i => hA.eigenvalues i = x).card := by
    intro P _
    have h1 : (G.adjMatrix ℝ).charpoly.roots.countP P =
        (Finset.univ.filter fun i => P (hA.eigenvalues i)).card := by
      rw [hroots, Multiset.countP_map, Finset.card_def, Finset.filter_val]
    rw [h1, Finset.card_eq_sum_card_fiberwise (f := hA.eigenvalues) (t := S.filter P)
      fun i hi => Finset.mem_filter.mpr ⟨hS i, (Finset.mem_filter.mp hi).2⟩]
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp hx).2, h⟩⟩
  simp only [cvetkovic, gt_iff_lt, hcnt]


/-  ### House Graph Tests -/

@[category test, AMS 5]
theorem house_indep : α(HouseGraph) = 2 := by
  rw [indep_num_eq_computable]
  decide

@[category test, AMS 5]
theorem house_dom : dominationNumber HouseGraph = 2 := by
  rw [dom_num_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem house_avg_dist : averageDistance HouseGraph = 7/5 := by
  rw [avg_dist_eq_computable,
    show computable_avg_dist HouseGraph = (7 / 5 : ℚ) by decide +kernel]
  norm_num

@[category test, AMS 5]
theorem house_diameter : ediam HouseGraph = 2 := by
  rw [ediam_eq_computable HouseGraph (by decide)]
  exact_mod_cast (by decide +kernel : computable_ediam HouseGraph = 2)

@[category test, AMS 5]
theorem house_radius : radius HouseGraph = 2 := by
  rw [radius_eq_computable HouseGraph (by decide)]
  exact_mod_cast (by decide +kernel : computable_radius HouseGraph = 2)

@[category test, AMS 5]
theorem house_girth : HouseGraph.girth = 3 := by
  have hcyc : (Walk.cons (show HouseGraph.Adj 2 3 by decide)
      (Walk.cons (show HouseGraph.Adj 3 4 by decide)
      (Walk.cons (show HouseGraph.Adj 4 2 by decide) Walk.nil))).IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]; decide
    · simp
    · decide
  refine le_antisymm ?_ (three_le_girth (fun hac => hac _ hcyc))
  simpa using girth_le_length hcyc

open scoped Classical in
@[category test, AMS 5]
theorem house_order : Fintype.card ↥(⊤ : Subgraph HouseGraph).verts = 5 := by
  rw [Fintype.card_congr SimpleGraph.Subgraph.topIso.toEquiv]
  rfl

@[category test, AMS 5]
theorem house_size : HouseGraph.edgeFinset.card = 6 := by
  decide +native

@[category test, AMS 5]
theorem house_szeged : szegedIndex HouseGraph = 24 := by
  rw [szeged_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem house_wiener : wienerIndex HouseGraph = 14 := by
  rw [wiener_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem house_min_deg : HouseGraph.minDegree = 2 := by
  decide +kernel

@[category test, AMS 5]
theorem house_max_deg : HouseGraph.maxDegree = 3 := by
  decide +kernel

@[category test, AMS 5]
theorem house_avg_deg : averageDegree HouseGraph = 12/5 := by
  unfold averageDegree; simp [Fintype.card_fin]; decide +kernel

@[category test, AMS 5]
theorem house_matching : matchingNumber HouseGraph = 2 := by
  classical
  have hbdd : BddAbove (Set.image (fun M : Subgraph HouseGraph => (M.edgeSet.toFinset.card : ℝ)) {M | M.IsMatching}) := by
    refine ⟨(Fintype.card (Fin 5) : ℝ), ?_⟩
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ Fintype.card (Fin 5)
    have hb := matching_card_bound HouseGraph M hM
    exact_mod_cast (by omega : M.edgeSet.toFinset.card ≤ Fintype.card (Fin 5))
  unfold matchingNumber
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ 2
    have hb := matching_card_bound HouseGraph M hM
    simp only [Fintype.card_fin] at hb
    exact_mod_cast (by omega : M.edgeSet.toFinset.card ≤ 2)
  · apply le_csSup hbdd
    refine ⟨HouseGraph.subgraphOfAdj (show HouseGraph.Adj 0 1 by decide) ⊔ HouseGraph.subgraphOfAdj (show HouseGraph.Adj 2 3 by decide), ?_, ?_⟩
    · exact (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _)
        (by rw [support_subgraphOfAdj, support_subgraphOfAdj]; simp [Set.disjoint_left])
    · simp

@[category test, AMS 5]
theorem house_residue : residue HouseGraph = 2 := by
  unfold residue; decide +native

@[category test, AMS 5]
theorem house_annihilation : annihilationNumber HouseGraph = 3 := by
  decide +kernel

@[category test, AMS 5]
theorem house_cvetkovic : cvetkovic HouseGraph = 3 := by
  classical
  let q : Polynomial ℝ := Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 2
  have hchar : (HouseGraph.adjMatrix ℝ).charpoly = Polynomial.X * (Polynomial.X + 2) * q := by
    have hM : (HouseGraph.adjMatrix ℝ).charmatrix =
        !![Polynomial.X, -1, 0, -1, 0;
           -1, Polynomial.X, -1, 0, 0;
           0, -1, Polynomial.X, -1, -1;
           -1, 0, -1, Polynomial.X, -1;
           0, 0, -1, -1, Polynomial.X] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [HouseGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromEdgeSet_adj]
    rw [Matrix.charpoly, hM, Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      pow_zero, pow_one, one_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.succAbove, q]
    ring
  have hq0 : q ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h
    norm_num [q] at this
  have hq_cont : Continuous fun x : ℝ => q.eval x := q.continuous
  have hr1 : ∃ r ∈ Set.Ioo (-2 : ℝ) (-1), q.eval r = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval (-2)) (q.eval (-1)) := by norm_num [q]
    exact intermediate_value_Ioo (by norm_num) hq_cont.continuousOn hmem
  have hr2 : ∃ r ∈ Set.Ioo (0 : ℝ) 1, q.eval r = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval 1) (q.eval 0) := by norm_num [q]
    exact intermediate_value_Ioo' (by norm_num) hq_cont.continuousOn hmem
  have hr3 : ∃ r ∈ Set.Ioo (1 : ℝ) 3, q.eval r = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval 1) (q.eval 3) := by norm_num [q]
    exact intermediate_value_Ioo (by norm_num) hq_cont.continuousOn hmem
  obtain ⟨r₁, ⟨_, hr1_hi⟩, hr1_eq⟩ := hr1
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2_eq⟩ := hr2
  obtain ⟨r₃, ⟨hr3_lo, _⟩, hr3_eq⟩ := hr3
  have hne12 : r₁ ≠ r₂ := by linarith
  have hne13 : r₁ ≠ r₃ := by linarith
  have hne23 : r₂ ≠ r₃ := by linarith
  have hq_roots : q.roots = ({r₁, r₂, r₃} : Multiset ℝ) := by
    have hnd : ({r₁, r₂, r₃} : Multiset ℝ).Nodup := by simp [hne12, hne13, hne23]
    have hle : ({r₁, r₂, r₃} : Multiset ℝ) ≤ q.roots :=
      (Multiset.le_iff_subset hnd).mpr fun x hx => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        exact (Polynomial.mem_roots hq0).mpr (by rcases hx with rfl | rfl | rfl <;> assumption)
    have hdeg : q.natDegree ≤ 3 := by dsimp only [q]; compute_degree!
    have hcard : q.roots.card ≤ ({r₁, r₂, r₃} : Multiset ℝ).card := by
      have := Polynomial.card_roots' q; simpa using by omega
    exact (Multiset.eq_of_le_of_card_le hle hcard).symm
  have hX2 : Polynomial.X + (2 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
    rw [Polynomial.C_neg, sub_neg_eq_add, map_ofNat]
  have hspec : (HouseGraph.adjMatrix ℝ).charpoly.roots = {0, -2, r₁, r₂, r₃} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
        (hX2 ▸ Polynomial.X_sub_C_ne_zero _)) hq0),
      Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
        (hX2 ▸ Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X, hX2, Polynomial.roots_X_sub_C, hq_roots]
    rfl
  dsimp only [cvetkovic]
  rw [hspec]
  have hsing : ∀ (P : ℝ → Prop) [DecidablePred P],
      Multiset.countP P ({r₃} : Multiset ℝ) = if P r₃ then 1 else 0 := fun P _ => by
    rw [show ({r₃} : Multiset ℝ) = r₃ ::ₘ 0 from rfl,
      Multiset.countP_cons, Multiset.countP_zero]
    split_ifs <;> rfl
  simp [hsing, show (0 : ℝ) < r₂ from hr2_lo, show (0 : ℝ) < r₃ from by linarith,
    show ¬ (0 : ℝ) < r₁ from by linarith, show r₁ < 0 from by linarith,
    show ¬ r₂ < 0 from by linarith, show ¬ r₃ < 0 from by linarith,
    show (0 : ℝ) ≠ r₁ from by linarith, show (0 : ℝ) ≠ r₂ from by linarith,
    show (0 : ℝ) ≠ r₃ from by linarith]


/-  ### K4 Tests -/

@[category test, AMS 5]
theorem K4_indep : α(K4) = 1 := by
  rw [indep_num_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem K4_dom : dominationNumber K4 = 1 := by
  rw [dom_num_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem K4_avg_dist : averageDistance K4 = 1 := by
  rw [avg_dist_eq_computable, show computable_avg_dist K4 = (1 : ℚ) from by decide +kernel]
  norm_num

@[category test, AMS 5]
theorem K4_diameter : ediam K4 = 1 := by
  rw [ediam_eq_computable K4 (by decide)]
  exact_mod_cast (by decide +kernel : computable_ediam K4 = 1)

@[category test, AMS 5]
theorem K4_radius : radius K4 = 1 := by
  rw [radius_eq_computable K4 (by decide)]
  exact_mod_cast (by decide +kernel : computable_radius K4 = 1)

@[category test, AMS 5]
theorem K4_girth : K4.girth = 3 := by
  have hcyc : (Walk.cons (show K4.Adj 0 1 by decide)
      (Walk.cons (show K4.Adj 1 2 by decide)
      (Walk.cons (show K4.Adj 2 0 by decide) Walk.nil))).IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]; decide
    · simp
    · decide
  refine le_antisymm ?_ (three_le_girth (fun hac => hac _ hcyc))
  simpa using girth_le_length hcyc

open scoped Classical in
@[category test, AMS 5]
theorem K4_order : Fintype.card ↥(⊤ : Subgraph K4).verts = 4 := by
  rw [Fintype.card_congr SimpleGraph.Subgraph.topIso.toEquiv]
  rfl

@[category test, AMS 5]
theorem K4_size : K4.edgeFinset.card = 6 := by
  decide +kernel

@[category test, AMS 5]
theorem K4_szeged : szegedIndex K4 = 6 := by
  rw [szeged_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem K4_wiener : wienerIndex K4 = 6 := by
  rw [wiener_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem K4_min_deg : K4.minDegree = 3 := by
  decide +kernel

@[category test, AMS 5]
theorem K4_max_deg : K4.maxDegree = 3 := by
  decide +kernel

@[category test, AMS 5]
theorem K4_avg_deg : averageDegree K4 = 3 := by
  unfold averageDegree
  simp [Fintype.card_fin]

@[category test, AMS 5]
theorem K4_matching : matchingNumber K4 = 2 := by
  classical
  have hbdd : BddAbove (Set.image (fun M : Subgraph K4 => (M.edgeSet.toFinset.card : ℝ)) {M | M.IsMatching}) := by
    refine ⟨(Fintype.card (Fin 4) : ℝ), ?_⟩
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ Fintype.card (Fin 4)
    have hb := matching_card_bound K4 M hM
    exact_mod_cast (by omega : M.edgeSet.toFinset.card ≤ Fintype.card (Fin 4))
  unfold matchingNumber
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ 2
    have hb := matching_card_bound K4 M hM
    simp only [Fintype.card_fin] at hb
    exact_mod_cast (by omega : M.edgeSet.toFinset.card ≤ 2)
  · apply le_csSup hbdd
    refine ⟨K4.subgraphOfAdj (show K4.Adj 0 1 by decide) ⊔ K4.subgraphOfAdj (show K4.Adj 2 3 by decide), ?_, ?_⟩
    · exact (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _)
        (by rw [support_subgraphOfAdj, support_subgraphOfAdj]; simp [Set.disjoint_left])
    · simp

@[category test, AMS 5]
theorem K4_residue : residue K4 = 1 := by
  unfold residue; decide +native

@[category test, AMS 5]
theorem K4_annihilation : annihilationNumber K4 = 2 := by
  decide +kernel

@[category test, AMS 5]
theorem K4_cvetkovic : cvetkovic K4 = 1 := by
  classical
  have hA := adjMatrix_isHermitian K4
  have hint : (K4.adjMatrix ℤ) ^ 2 - 2 * (K4.adjMatrix ℤ) - 3 = 0 := by decide
  have hp : Polynomial.aeval (K4.adjMatrix ℝ)
      (Polynomial.X ^ 2 - 2 * Polynomial.X - 3 : Polynomial ℝ) = 0 := by
    have h := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) hint
    simpa only [map_sub, map_mul, map_pow, map_ofNat, map_zero,
      Polynomial.aeval_X, adjMatrix_map_int] using h
  have hmem : ∀ i, hA.eigenvalues i ∈ ({3, -1} : Finset ℝ) := fun i => by
    have hv := eval_eigenvalues_eq_zero_of_aeval hA _ hp i
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat] at hv
    have hfac : (hA.eigenvalues i - 3) * (hA.eigenvalues i - (-1)) = 0 := by linarith
    simpa only [mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton] using hfac
  have htr0 : (∑ i, hA.eigenvalues i ^ 0) = 4 := by simp
  have htr1 := sum_eigenvalues_pow_eq K4 1 0 (by decide)
  rw [sum_pow_eq_sum_card_filter _ _ hmem] at htr0 htr1
  simp only [Finset.sum_insert (by norm_num : (3 : ℝ) ∉ ({-1} : Finset ℝ)),
    Finset.sum_singleton] at htr0 htr1
  set m3 := (Finset.univ.filter fun i => hA.eigenvalues i = 3).card
  set m1 := (Finset.univ.filter fun i => hA.eigenvalues i = -1).card
  norm_num at htr0 htr1
  have hm3 : m3 = 1 := by exact_mod_cast (by linarith : (m3 : ℝ) = 1)
  have hm1 : m1 = 3 := by exact_mod_cast (by linarith : (m1 : ℝ) = 3)
  rw [cvetkovic_of_spectrum K4 _ hmem]
  simp only [Finset.filter_insert, Finset.filter_singleton,
    show ¬ ((0 : ℝ) = 3) by norm_num, show ¬ ((0 : ℝ) = -1) by norm_num,
    show (0 : ℝ) < 3 by norm_num, show ¬ ((0 : ℝ) < -1) by norm_num,
    show ¬ ((3 : ℝ) < 0) by norm_num, show (-1 : ℝ) < 0 by norm_num,
    ↓reduceIte, Finset.sum_empty, Finset.sum_singleton, zero_add]
  exact (by rw [hm3, hm1]; rfl : min m3 m1 = 1)


/-  ### Petersen Graph Tests -/

@[category test, AMS 5]
theorem petersen_indep : α(PetersenGraph) = 4 := by
  rw [indep_num_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem petersen_dom : dominationNumber PetersenGraph = 3 := by
  rw [dom_num_eq_computable]; decide +native

@[category test, AMS 5]
theorem petersen_avg_dist : averageDistance PetersenGraph = 5/3 := by
  rw [avg_dist_eq_computable,
    show computable_avg_dist PetersenGraph = (5 / 3 : ℚ) from by decide +kernel]
  norm_num

@[category test, AMS 5]
theorem petersen_diameter : ediam PetersenGraph = 2 := by
  rw [ediam_eq_computable PetersenGraph (by decide)]
  exact_mod_cast (by decide +native : computable_ediam PetersenGraph = 2)

@[category test, AMS 5]
theorem petersen_radius : radius PetersenGraph = 2 := by
  rw [radius_eq_computable PetersenGraph (by decide)]
  exact_mod_cast (by decide +kernel : computable_radius PetersenGraph = 2)

@[category test, AMS 5]
theorem petersen_girth : PetersenGraph.girth = 5 := by
  have hfive : cycleGraph 5 ⊑ PetersenGraph := by
    let vertices : Fin 5 → PetersenVertex :=
      ![⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{0, 4}, by decide⟩,
        ⟨{1, 2}, by decide⟩, ⟨{3, 4}, by decide⟩]
    have hinj : Function.Injective vertices := by decide +kernel
    have hadj : ∀ a b, (cycleGraph 5).Adj a b → PetersenGraph.Adj (vertices a) (vertices b) := by
      decide +kernel
    exact ⟨⟨⟨vertices, fun h => hadj _ _ h⟩, hinj⟩⟩
  obtain ⟨_, w, hw, hwlength⟩ := (cycleGraph_isContained_iff (by decide)).1 hfive
  refine le_antisymm ((girth_le_length hw).trans_eq hwlength) ?_
  obtain ⟨v, p, hp, hlength⟩ := exists_girth_eq_length.mpr (fun h => h _ hw)
  rw [hlength]
  by_contra! hshort
  have := hp.three_le_length
  rcases (show p.length = 3 ∨ p.length = 4 by omega) with hthree | hfour
  · obtain ⟨f⟩ := (cycleGraph_isContained_iff (n := 3) (by decide)).2 ⟨v, p, hp, hthree⟩
    have hnoTriangle : ∀ a b c : PetersenVertex,
        PetersenGraph.Adj a b → PetersenGraph.Adj b c → PetersenGraph.Adj c a → False := by
      decide +kernel
    exact hnoTriangle (f 0) (f 1) (f 2)
      (f.toHom.map_rel (by decide)) (f.toHom.map_rel (by decide)) (f.toHom.map_rel (by decide))
  · obtain ⟨f⟩ := (cycleGraph_isContained_iff (n := 4) (by decide)).2 ⟨v, p, hp, hfour⟩
    have hnoSquare : ∀ a b c d : PetersenVertex,
        PetersenGraph.Adj a b → PetersenGraph.Adj b c → PetersenGraph.Adj c d →
        PetersenGraph.Adj d a → a ≠ c → b ≠ d → False := by
      decide +kernel
    exact hnoSquare (f 0) (f 1) (f 2) (f 3)
      (f.toHom.map_rel (by decide)) (f.toHom.map_rel (by decide))
      (f.toHom.map_rel (by decide)) (f.toHom.map_rel (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))

open scoped Classical in
@[category test, AMS 5]
theorem petersen_order : Fintype.card ↥(⊤ : Subgraph PetersenGraph).verts = 10 := by
  rw [Fintype.card_congr SimpleGraph.Subgraph.topIso.toEquiv]
  rfl

@[category test, AMS 5]
theorem petersen_size : PetersenGraph.edgeFinset.card = 15 := by
  decide +native

@[category test, AMS 5]
theorem petersen_szeged : szegedIndex PetersenGraph = 135 := by
  rw [szeged_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem petersen_wiener : wienerIndex PetersenGraph = 75 := by
  rw [wiener_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem petersen_min_deg : PetersenGraph.minDegree = 3 := by
  decide +kernel

@[category test, AMS 5]
theorem petersen_max_deg : PetersenGraph.maxDegree = 3 := by
  decide +kernel

@[category test, AMS 5]
theorem petersen_avg_deg : averageDegree PetersenGraph = 3 := by
  unfold averageDegree; simp [Fintype.card_fin]; decide +kernel

@[category test, AMS 5]
theorem petersen_matching : matchingNumber PetersenGraph = 5 := by
  classical
  have hbdd : BddAbove (Set.image (fun M : Subgraph PetersenGraph => (M.edgeSet.toFinset.card : ℝ)) {M | M.IsMatching}) := by
    refine ⟨(Fintype.card PetersenVertex : ℝ), ?_⟩
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ Fintype.card PetersenVertex
    have hb := matching_card_bound PetersenGraph M hM
    exact_mod_cast (by omega : M.edgeSet.toFinset.card ≤ Fintype.card PetersenVertex)
  unfold matchingNumber
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ 5
    have hb := matching_card_bound PetersenGraph M hM
    simp only [card_petersenVertex] at hb
    exact_mod_cast (by omega : M.edgeSet.toFinset.card ≤ 5)
  · apply le_csSup hbdd
    refine ⟨PetersenGraph.subgraphOfAdj (show PetersenGraph.Adj (⟨{0, 1}, by decide⟩ : PetersenVertex) (⟨{2, 3}, by decide⟩ : PetersenVertex) by decide) ⊔ PetersenGraph.subgraphOfAdj (show PetersenGraph.Adj (⟨{0, 2}, by decide⟩ : PetersenVertex) (⟨{3, 4}, by decide⟩ : PetersenVertex) by decide) ⊔ PetersenGraph.subgraphOfAdj (show PetersenGraph.Adj (⟨{0, 3}, by decide⟩ : PetersenVertex) (⟨{1, 4}, by decide⟩ : PetersenVertex) by decide) ⊔ PetersenGraph.subgraphOfAdj (show PetersenGraph.Adj (⟨{0, 4}, by decide⟩ : PetersenVertex) (⟨{1, 2}, by decide⟩ : PetersenVertex) by decide) ⊔ PetersenGraph.subgraphOfAdj (show PetersenGraph.Adj (⟨{1, 3}, by decide⟩ : PetersenVertex) (⟨{2, 4}, by decide⟩ : PetersenVertex) by decide), ?_, ?_⟩
    · apply Subgraph.IsMatching.sup
      · apply Subgraph.IsMatching.sup
        · apply Subgraph.IsMatching.sup
          · exact (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _)
              (by rw [support_subgraphOfAdj, support_subgraphOfAdj]; (simp [Set.disjoint_left]; decide))
          · exact Subgraph.IsMatching.subgraphOfAdj _
          · apply Set.disjoint_of_subset (Subgraph.support_subset_verts _) (Subgraph.support_subset_verts _)
            (simp [Subgraph.verts_sup, subgraphOfAdj_verts, Set.disjoint_left]; decide)
        · exact Subgraph.IsMatching.subgraphOfAdj _
        · apply Set.disjoint_of_subset (Subgraph.support_subset_verts _) (Subgraph.support_subset_verts _)
          (simp [Subgraph.verts_sup, subgraphOfAdj_verts, Set.disjoint_left]; decide)
      · exact Subgraph.IsMatching.subgraphOfAdj _
      · apply Set.disjoint_of_subset (Subgraph.support_subset_verts _) (Subgraph.support_subset_verts _)
        (simp [Subgraph.verts_sup, subgraphOfAdj_verts, Set.disjoint_left]; decide)
    · simp; norm_cast

@[category test, AMS 5]
theorem petersen_residue : residue PetersenGraph = 3 := by
  unfold residue; decide +native

@[category test, AMS 5]
theorem petersen_annihilation : annihilationNumber PetersenGraph = 5 := by
  decide +kernel

@[category test, AMS 5]
theorem petersen_cvetkovic : cvetkovic PetersenGraph = 4 := by
  classical
  have hA := adjMatrix_isHermitian PetersenGraph
  have hint : (PetersenGraph.adjMatrix ℤ) ^ 3 - 2 * (PetersenGraph.adjMatrix ℤ) ^ 2 -
      5 * (PetersenGraph.adjMatrix ℤ) + 6 = 0 := by
    let A := PetersenGraph.adjMatrix ℤ
    let J : Matrix PetersenVertex PetersenVertex ℤ := Matrix.of fun _ _ => 1
    have h1 : A * A + A - 2 = J := by decide +kernel
    have h2 : A * J = 3 * J := by decide +kernel
    calc A ^ 3 - 2 * A ^ 2 - 5 * A + 6 = (A - 3) * (A * A + A - 2) := by
          noncomm_ring; congr 3; norm_num
      _ = (A - 3) * J := by rw [h1]
      _ = A * J - 3 * J := by noncomm_ring
      _ = 0 := by rw [h2, sub_self]
  have hp : Polynomial.aeval (PetersenGraph.adjMatrix ℝ)
      (Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - 5 * Polynomial.X + 6 : Polynomial ℝ) = 0 := by
    have h := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) hint
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero,
      Polynomial.aeval_X, adjMatrix_map_int] using h
  have hmem : ∀ i, hA.eigenvalues i ∈ ({3, 1, -2} : Finset ℝ) := fun i => by
    have hv := eval_eigenvalues_eq_zero_of_aeval hA _ hp i
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat] at hv
    have hfac :
        (hA.eigenvalues i - 3) * ((hA.eigenvalues i - 1) * (hA.eigenvalues i - (-2))) = 0 := by
      linarith
    simpa only [mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton] using hfac
  have htr0 : (∑ i, hA.eigenvalues i ^ 0) = 10 := by simp [Fintype.card_subtype, Nat.choose]
  have htr1 := sum_eigenvalues_pow_eq PetersenGraph 1 0 (by decide +kernel)
  have htr2 := sum_eigenvalues_pow_eq PetersenGraph 2 30 (by decide +kernel)
  rw [sum_pow_eq_sum_card_filter _ _ hmem] at htr0 htr1 htr2
  simp only [Finset.sum_insert (by norm_num : (3 : ℝ) ∉ ({1, -2} : Finset ℝ)),
    Finset.sum_insert (by norm_num : (1 : ℝ) ∉ ({-2} : Finset ℝ)),
    Finset.sum_singleton] at htr0 htr1 htr2
  norm_num at htr0 htr1 htr2
  set m3 := (Finset.univ.filter fun i => hA.eigenvalues i = 3).card
  set m1 := (Finset.univ.filter fun i => hA.eigenvalues i = 1).card
  set m2 := (Finset.univ.filter fun i => hA.eigenvalues i = -2).card
  have hm3 : m3 = 1 := by exact_mod_cast (by linarith : (m3 : ℝ) = 1)
  have hm1 : m1 = 5 := by exact_mod_cast (by linarith : (m1 : ℝ) = 5)
  have hm2 : m2 = 4 := by exact_mod_cast (by linarith : (m2 : ℝ) = 4)
  rw [cvetkovic_of_spectrum PetersenGraph _ hmem]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  norm_num
  convert (by rw [hm3, hm1, hm2]; rfl : min (m3 + m1) m2 = 4)


/-  ### C6 Tests -/

@[category test, AMS 5]
theorem C6_indep : α(C6) = 3 := by
  rw [indep_num_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem C6_dom : dominationNumber C6 = 2 := by
  rw [dom_num_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem C6_avg_dist : averageDistance C6 = 9/5 := by
  rw [avg_dist_eq_computable, show computable_avg_dist C6 = (9 / 5 : ℚ) from by decide +kernel]
  norm_num

@[category test, AMS 5]
theorem C6_diameter : ediam C6 = 3 := by
  rw [ediam_eq_computable C6 (by decide)]
  exact_mod_cast (by decide +kernel : computable_ediam C6 = 3)

@[category test, AMS 5]
theorem C6_radius : radius C6 = 3 := by
  rw [radius_eq_computable C6 (by decide)]
  exact_mod_cast (by decide +kernel : computable_radius C6 = 3)

@[category test, AMS 5]
theorem C6_girth : C6.girth = 6 := by
  have hcycle := cycleGraph.isCycle_cycle (n := 3)
  refine le_antisymm (by simpa [C6, cycleGraph.length_cycle] using girth_le_length hcycle) ?_
  obtain ⟨v, p, hp, hlength⟩ := exists_girth_eq_length.mpr (fun h => h _ hcycle)
  rw [hlength]
  by_contra! hshort
  have heven := ((cycleGraph.bicoloring_of_even 6 (by decide)).even_length_iff_congr p).2 Iff.rfl
  have hfour : p.length = 4 := by
    obtain ⟨k, hk⟩ := heven
    have := hp.three_le_length
    omega
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (n := 4) (by decide)).2 ⟨v, p, hp, hfour⟩
  have hnoSquare : ∀ a b c d : Fin 6,
      C6.Adj a b → C6.Adj b c → C6.Adj c d → C6.Adj d a → a ≠ c → b ≠ d → False := by
    decide +kernel
  exact hnoSquare (f 0) (f 1) (f 2) (f 3)
    (f.toHom.map_rel (by decide)) (f.toHom.map_rel (by decide))
    (f.toHom.map_rel (by decide)) (f.toHom.map_rel (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide))

open scoped Classical in
@[category test, AMS 5]
theorem C6_order : Fintype.card ↥(⊤ : Subgraph C6).verts = 6 := by
  rw [Fintype.card_congr SimpleGraph.Subgraph.topIso.toEquiv]
  rfl

@[category test, AMS 5]
theorem C6_size : C6.edgeFinset.card = 6 := by
  decide +kernel

@[category test, AMS 5]
theorem C6_szeged : szegedIndex C6 = 54 := by
  rw [szeged_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem C6_wiener : wienerIndex C6 = 27 := by
  rw [wiener_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem C6_min_deg : C6.minDegree = 2 := by
  decide +kernel

@[category test, AMS 5]
theorem C6_max_deg : C6.maxDegree = 2 := by
  decide +kernel

@[category test, AMS 5]
theorem C6_avg_deg : averageDegree C6 = 2 := by
  unfold averageDegree; simp [Fintype.card_fin]; decide +kernel

@[category test, AMS 5]
theorem C6_matching : matchingNumber C6 = 3 := by
  classical
  have hbdd : BddAbove (Set.image (fun M : Subgraph C6 => (M.edgeSet.toFinset.card : ℝ)) {M | M.IsMatching}) := by
    refine ⟨(Fintype.card (Fin 6) : ℝ), ?_⟩
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ Fintype.card (Fin 6)
    have hb := matching_card_bound C6 M hM
    exact_mod_cast (by omega : M.edgeSet.toFinset.card ≤ Fintype.card (Fin 6))
  unfold matchingNumber
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ 3
    have hb := matching_card_bound C6 M hM
    simp only [Fintype.card_fin] at hb
    exact_mod_cast (by omega : M.edgeSet.toFinset.card ≤ 3)
  · apply le_csSup hbdd
    refine ⟨C6.subgraphOfAdj (show C6.Adj 0 1 by decide) ⊔ C6.subgraphOfAdj (show C6.Adj 2 3 by decide) ⊔ C6.subgraphOfAdj (show C6.Adj 4 5 by decide), ?_, ?_⟩
    · apply Subgraph.IsMatching.sup
      · exact (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _)
          (by rw [support_subgraphOfAdj, support_subgraphOfAdj]; simp [Set.disjoint_left])
      · exact Subgraph.IsMatching.subgraphOfAdj _
      · apply Set.disjoint_of_subset (Subgraph.support_subset_verts _) (Subgraph.support_subset_verts _)
        simp [Subgraph.verts_sup, subgraphOfAdj_verts, Set.disjoint_left]
    · simp

@[category test, AMS 5]
theorem C6_residue : residue C6 = 2 := by
  unfold residue; decide +native

@[category test, AMS 5]
theorem C6_annihilation : annihilationNumber C6 = 3 := by
  decide +kernel

@[category test, AMS 5]
theorem C6_cvetkovic : cvetkovic C6 = 3 := by
  classical
  have hA := adjMatrix_isHermitian C6
  have hint : (C6.adjMatrix ℤ) ^ 4 - 5 * (C6.adjMatrix ℤ) ^ 2 + 4 = 0 := by
    let A := C6.adjMatrix ℤ
    let B : Matrix (Fin 6) (Fin 6) ℤ :=
      Matrix.of fun i j => if i = j then 2 else if i - j = 2 ∨ j - i = 2 then 1 else 0
    have h1 : A * A = B := by decide +kernel
    have h2 : B * B - 5 * B + 4 = 0 := by decide +kernel
    calc A ^ 4 - 5 * A ^ 2 + 4 = (A * A) * (A * A) - 5 * (A * A) + 4 := by noncomm_ring
      _ = B * B - 5 * B + 4 := by rw [h1]
      _ = 0 := h2
  have hp : Polynomial.aeval (C6.adjMatrix ℝ)
      (Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 4 : Polynomial ℝ) = 0 := by
    have h := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) hint
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero,
      Polynomial.aeval_X, adjMatrix_map_int] using h
  have hmem : ∀ i, hA.eigenvalues i ∈ ({2, 1, -1, -2} : Finset ℝ) := fun i => by
    have hv := eval_eigenvalues_eq_zero_of_aeval hA _ hp i
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat] at hv
    have hfac : (hA.eigenvalues i - 2) * ((hA.eigenvalues i - 1) *
        ((hA.eigenvalues i - (-1)) * (hA.eigenvalues i - (-2)))) = 0 := by linarith
    simpa only [mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton] using hfac
  have htr0 : (∑ i, hA.eigenvalues i ^ 0) = 6 := by simp
  have htr1 := sum_eigenvalues_pow_eq C6 1 0 (by decide +kernel)
  have htr2 := sum_eigenvalues_pow_eq C6 2 12 (by decide +kernel)
  have htr3 := sum_eigenvalues_pow_eq C6 3 0 (by decide +kernel)
  rw [sum_pow_eq_sum_card_filter _ _ hmem] at htr0 htr1 htr2 htr3
  simp only [Finset.sum_insert (by norm_num : (2 : ℝ) ∉ ({1, -1, -2} : Finset ℝ)),
    Finset.sum_insert (by norm_num : (1 : ℝ) ∉ ({-1, -2} : Finset ℝ)),
    Finset.sum_insert (by norm_num : (-1 : ℝ) ∉ ({-2} : Finset ℝ)),
    Finset.sum_singleton] at htr0 htr1 htr2 htr3
  norm_num at htr0 htr1 htr2 htr3
  set m2 := (Finset.univ.filter fun i => hA.eigenvalues i = 2).card
  set m1 := (Finset.univ.filter fun i => hA.eigenvalues i = 1).card
  set mn1 := (Finset.univ.filter fun i => hA.eigenvalues i = -1).card
  set mn2 := (Finset.univ.filter fun i => hA.eigenvalues i = -2).card
  have hm2 : m2 = 1 := by exact_mod_cast (by linarith : (m2 : ℝ) = 1)
  have hm1 : m1 = 2 := by exact_mod_cast (by linarith : (m1 : ℝ) = 2)
  have hmn1 : mn1 = 2 := by exact_mod_cast (by linarith : (mn1 : ℝ) = 2)
  have hmn2 : mn2 = 1 := by exact_mod_cast (by linarith : (mn2 : ℝ) = 1)
  rw [cvetkovic_of_spectrum C6 _ hmem]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  norm_num
  convert (by rw [hm2, hm1, hmn1, hmn2]; rfl : min (m2 + m1) (mn1 + mn2) = 3)

/-  ### Star5 Tests -/

@[category test, AMS 5]
theorem Star5_indep : α(Star5) = 5 := by
  rw [indep_num_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem Star5_dom : dominationNumber Star5 = 1 := by
  rw [dom_num_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem Star5_avg_dist : averageDistance Star5 = 5/3 := by
  rw [avg_dist_eq_computable,
    show computable_avg_dist Star5 = (5 / 3 : ℚ) from by decide +kernel]
  norm_num

@[category test, AMS 5]
theorem Star5_diameter : ediam Star5 = 2 := by
  rw [ediam_eq_computable Star5 (by decide)]
  exact_mod_cast (by decide +kernel : computable_ediam Star5 = 2)

@[category test, AMS 5]
theorem Star5_radius : radius Star5 = 1 := by
  rw [radius_eq_computable Star5 (by decide)]
  exact_mod_cast (by decide +kernel : computable_radius Star5 = 1)

@[category test, AMS 5]
theorem Star5_girth : Star5.egirth = ⊤ := by
  rw [egirth_eq_top]
  have key : ∀ (b : Fin 5) (c : Star5.Walk (Sum.inr b) (Sum.inr b)), ¬ c.IsCycle := by
    intro b c hc
    have h1 := c.adj_snd hc.not_nil
    have h2 := c.adj_penultimate hc.not_nil
    have hs : c.snd.isLeft := by
      simp only [Star5, completeBipartiteGraph, Sum.isRight_inr, Sum.isLeft_inr] at h1
      tauto
    have hp : c.penultimate.isLeft := by
      simp only [Star5, completeBipartiteGraph, Sum.isRight_inr, Sum.isLeft_inr] at h2
      tauto
    apply hc.snd_ne_penultimate
    obtain ⟨x, hx⟩ := Sum.isLeft_iff.mp hs
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp hp
    rw [hx, hy, Subsingleton.elim x y]
  intro v c hc
  cases v with
  | inr b => exact key b c hc
  | inl a =>
    have h1 := c.adj_snd hc.not_nil
    obtain ⟨b, hb⟩ : ∃ b, c.snd = Sum.inr b := by
      rcases hsnd : c.snd with x | y
      · rw [hsnd] at h1; simp [Star5, completeBipartiteGraph] at h1
      · exact ⟨y, rfl⟩
    have hmem : Sum.inr b ∈ c.support := hb ▸ List.mem_of_mem_tail (c.snd_mem_tail_support hc.not_nil)
    exact key b (c.rotate _ hmem) (hc.rotate hmem)

open scoped Classical in
@[category test, AMS 5]
theorem Star5_order : Fintype.card ↥(⊤ : Subgraph Star5).verts = 6 := by
  rw [Fintype.card_congr SimpleGraph.Subgraph.topIso.toEquiv]
  rfl

@[category test, AMS 5]
theorem Star5_size : Star5.edgeFinset.card = 5 := by
  decide +kernel

@[category test, AMS 5]
theorem Star5_szeged : szegedIndex Star5 = 25 := by
  rw [szeged_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem Star5_wiener : wienerIndex Star5 = 25 := by
  rw [wiener_eq_computable]; decide +kernel

@[category test, AMS 5]
theorem Star5_min_deg : Star5.minDegree = 1 := by
  decide +kernel

@[category test, AMS 5]
theorem Star5_max_deg : Star5.maxDegree = 5 := by
  decide +kernel

@[category test, AMS 5]
theorem Star5_avg_deg : averageDegree Star5 = 5/3 := by
  unfold averageDegree; simp [Fintype.card_sum, Fintype.card_fin]; decide +kernel

@[category test, AMS 5]
theorem Star5_matching : matchingNumber Star5 = 1 := by
  classical
  have hle : ∀ M : Subgraph Star5, M.IsMatching → M.edgeSet.toFinset.card ≤ 1 := by
    intro M hM
    have hcenter : ∀ e ∈ M.edgeSet, (Sum.inl 0 : Fin 1 ⊕ Fin 5) ∈ e := by
      intro e he
      induction e using Sym2.inductionOn with | _ a b =>
      rw [Subgraph.mem_edgeSet] at he
      have hadj := he.adj_sub
      simp only [Star5, completeBipartiteGraph] at hadj
      rw [Sym2.mem_iff]
      rcases hadj with ⟨ha, _⟩ | ⟨_, hb⟩
      · left; obtain ⟨a', rfl⟩ := Sum.isLeft_iff.mp ha; exact congrArg Sum.inl (Subsingleton.elim 0 a')
      · right; obtain ⟨b', rfl⟩ := Sum.isLeft_iff.mp hb; exact congrArg Sum.inl (Subsingleton.elim 0 b')
    rw [Finset.card_le_one]
    intro e he f hf
    rw [Set.mem_toFinset] at he hf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (hcenter e he)
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp (hcenter f hf)
    rw [Subgraph.mem_edgeSet] at he hf
    rw [hM.eq_of_adj_left he hf]
  have hbdd : BddAbove (Set.image (fun M : Subgraph Star5 => (M.edgeSet.toFinset.card : ℝ)) {M | M.IsMatching}) := by
    refine ⟨1, ?_⟩
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ 1
    exact_mod_cast hle M hM
  unfold matchingNumber
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
    rintro x ⟨M, hM, rfl⟩
    show (M.edgeSet.toFinset.card : ℝ) ≤ 1
    exact_mod_cast hle M hM
  · apply le_csSup hbdd
    refine ⟨Star5.subgraphOfAdj (show Star5.Adj (Sum.inl 0) (Sum.inr 0) by simp [Star5, completeBipartiteGraph]), ?_, ?_⟩
    · exact Subgraph.IsMatching.subgraphOfAdj _
    · simp

@[category test, AMS 5]
theorem Star5_residue : residue Star5 = 5 := by
  unfold residue; decide +native

@[category test, AMS 5]
theorem Star5_annihilation : annihilationNumber Star5 = 5 := by
  decide +kernel

@[category test, AMS 5]
theorem Star5_cvetkovic : cvetkovic Star5 = 5 := by
  classical
  have hA := adjMatrix_isHermitian Star5
  have hint : (Star5.adjMatrix ℤ) ^ 3 - 5 * (Star5.adjMatrix ℤ) = 0 := by decide +kernel
  have hp : Polynomial.aeval (Star5.adjMatrix ℝ)
      (Polynomial.X ^ 3 - 5 * Polynomial.X : Polynomial ℝ) = 0 := by
    have h := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) hint
    simpa only [map_sub, map_mul, map_pow, map_ofNat, map_zero,
      Polynomial.aeval_X, adjMatrix_map_int] using h
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hmem :
      ∀ i, hA.eigenvalues i ∈ ({0, Real.sqrt 5, -Real.sqrt 5} : Finset ℝ) := fun i => by
    have hv := eval_eigenvalues_eq_zero_of_aeval hA _ hp i
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat] at hv
    have hfac : hA.eigenvalues i * ((hA.eigenvalues i - Real.sqrt 5) *
        (hA.eigenvalues i - (-Real.sqrt 5))) = 0 := by
      linear_combination hv - hA.eigenvalues i * h5sq
    simpa only [mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton] using hfac
  have htr0 : (∑ i, hA.eigenvalues i ^ 0) = 6 := by simp
  have htr1 := sum_eigenvalues_pow_eq Star5 1 0 (by decide +kernel)
  have htr2 := sum_eigenvalues_pow_eq Star5 2 10 (by decide +kernel)
  rw [sum_pow_eq_sum_card_filter _ _ hmem] at htr0 htr1 htr2
  have hne0 : (0 : ℝ) ∉ ({Real.sqrt 5, -Real.sqrt 5} : Finset ℝ) := by
    simp [h5pos.ne', h5pos.ne]
  have hne1 : Real.sqrt 5 ∉ ({-Real.sqrt 5} : Finset ℝ) := by
    simp only [Finset.mem_singleton]; linarith
  simp only [Finset.sum_insert hne0, Finset.sum_insert hne1, Finset.sum_singleton] at htr0 htr1 htr2
  norm_num at htr0 htr1 htr2
  set m0 := (Finset.univ.filter fun i => hA.eigenvalues i = 0).card
  set mp := (Finset.univ.filter fun i => hA.eigenvalues i = Real.sqrt 5).card
  set mn := (Finset.univ.filter fun i => hA.eigenvalues i = -Real.sqrt 5).card
  have hpm : (mp : ℝ) = (mn : ℝ) := by nlinarith
  have hmp' : (mp : ℝ) = 1 := by nlinarith
  have hmp : mp = 1 := by exact_mod_cast hmp'
  have hmn : mn = 1 := by exact_mod_cast (by linarith : (mn : ℝ) = 1)
  have hm0 : m0 = 4 := by exact_mod_cast (by linarith : (m0 : ℝ) = 4)
  rw [cvetkovic_of_spectrum Star5 _ hmem]
  simp [Finset.filter_insert, Finset.filter_singleton, h5pos, h5pos.ne, h5pos.ne',
    show ¬ Real.sqrt 5 < 0 by linarith, show ¬ (0 : ℝ) < -Real.sqrt 5 by linarith,
    show -Real.sqrt 5 < 0 by linarith]
  convert (by rw [hm0, hmp, hmn]; rfl : m0 + min mp mn = 5)

end WrittenOnTheWallII.Test
