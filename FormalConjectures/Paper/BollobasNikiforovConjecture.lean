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
# The Bollobás–Nikiforov conjecture

Let $G$ be a finite simple graph on $n \ge 2$ vertices with $m$ edges and clique number
$\omega(G)$, and let $\lambda_1(G) \ge \lambda_2(G) \ge \cdots \ge \lambda_n(G)$ be the
eigenvalues of its adjacency matrix $A(G)$. Bollobás and Nikiforov [BN07] conjectured that
if $G$ is not a complete graph, then
$$\lambda_1(G)^2 + \lambda_2(G)^2 \le 2\left(1 - \frac{1}{\omega(G)}\right) m.$$
The triangle-free case ($\omega(G) \le 2$) was proved by Lin, Ning, and Wu [LNW21], while
the general conjecture remains open for $\omega(G) \ge 3$.

*References:*
- [BN07] B. Bollobás and V. Nikiforov, *Cliques and the spectral radius*,
  J. Combin. Theory Ser. B 97 (2007), 859–865, Conjecture 1.
- [Ni02] V. Nikiforov, *Some inequalities for the largest eigenvalue of a graph*,
  Combin. Probab. Comput. 11 (2002), 179–189.
- [LNW21] H. Lin, B. Ning, and B. Wu, *Eigenvalues and triangles in graphs*,
  Combin. Probab. Comput. 30 (2021), 258–270.
- [Gi26] P. Giacomelli, *The Bollobás–Nikiforov inequality for complete multipartite graphs,
  with remarks on the $K_4$-free case*, arXiv:2603.26379 (2026).
-/

@[expose] public section

namespace BollobasNikiforovConjecture

open SimpleGraph Matrix

/-- The largest eigenvalue $\lambda_1(G)$ of the adjacency matrix of $G$. -/
noncomputable def largestEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 1 ≤ Fintype.card V) : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩

/-- The second largest eigenvalue $\lambda_2(G)$ of the adjacency matrix of $G$. -/
noncomputable def secondLargestEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩

/--
**The Bollobás–Nikiforov conjecture** [BN07, Conjecture 1].

For every finite simple non-complete graph $G \ne K_n$ on $n \ge 2$ vertices with $m$ edges
and clique number $\omega(G)$, the two largest adjacency eigenvalues $\lambda_1(G) \ge \lambda_2(G)$
satisfy
$$\lambda_1(G)^2 + \lambda_2(G)^2 \le 2\left(1 - \frac{1}{\omega(G)}\right) m.$$
-/
@[category research open, AMS 5]
theorem bollobas_nikiforov_conjecture {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    (largestEigenvalue G (by omega)) ^ 2 + (secondLargestEigenvalue G hV) ^ 2 ≤
      2 * (1 - 1 / (G.cliqueNum : ℝ)) * (G.edgeFinset.card : ℝ) := by
  sorry

/--
**Triangle-free case of the Bollobás–Nikiforov conjecture** (Lin, Ning, and Wu [LNW21]).

For every finite simple non-complete triangle-free graph $G$ on $n \ge 2$ vertices with $m$ edges,
$\lambda_1(G)^2 + \lambda_2(G)^2 \le m$.
-/
@[category research solved, AMS 5]
theorem bollobas_nikiforov_conjecture.variants.triangle_free {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (hne : G ≠ ⊤) (htf : G.CliqueFree 3) :
    (largestEigenvalue G (by omega)) ^ 2 + (secondLargestEigenvalue G hV) ^ 2 ≤
      (G.edgeFinset.card : ℝ) := by
  sorry

/-- The eigenvalues are ordered so that $\lambda_2(G) \le \lambda_1(G)$. -/
@[category API, AMS 5]
theorem secondLargestEigenvalue_le_largestEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    secondLargestEigenvalue G hV ≤ largestEigenvalue G (by omega) := by
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))

/-- The sum of squares of the adjacency eigenvalues equals twice the number of edges:
$\sum_i \lambda_i(G)^2 = \operatorname{tr}(A(G)^2) = 2|E(G)|$. -/
@[category API, AMS 5]
theorem sum_sq_eigenvalues₀_eq_two_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 =
      2 * (G.edgeFinset.card : ℝ) := by
  set hA := G.isHermitian_adjMatrix ℝ
  set A : Matrix V V ℝ := G.adjMatrix ℝ
  have hsum_eq : ∑ i : Fin (Fintype.card V), (hA.eigenvalues₀ i) ^ 2 =
      ∑ v : V, (hA.eigenvalues v) ^ 2 := by
    simpa [Matrix.IsHermitian.eigenvalues] using
      (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
        (fun i => (hA.eigenvalues₀ i) ^ 2)).symm
  rw [hsum_eq]
  have hspec : A = (hA.eigenvectorUnitary : Matrix V V ℝ) *
      Matrix.diagonal hA.eigenvalues * star (hA.eigenvectorUnitary : Matrix V V ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hU_mul : star (hA.eigenvectorUnitary : Matrix V V ℝ) *
      (hA.eigenvectorUnitary : Matrix V V ℝ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have htrace_sq : (A * A).trace = ∑ v : V, (hA.eigenvalues v) ^ 2 := by
    calc
      (A * A).trace
        = ((hA.eigenvectorUnitary : Matrix V V ℝ) *
            (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) *
            star (hA.eigenvectorUnitary : Matrix V V ℝ)).trace := by
          conv_lhs => rw [hspec]
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (star (hA.eigenvectorUnitary : Matrix V V ℝ)), hU_mul,
            Matrix.one_mul]
      _ = (star (hA.eigenvectorUnitary : Matrix V V ℝ) *
            ((hA.eigenvectorUnitary : Matrix V V ℝ) *
              (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues))).trace := by
          rw [Matrix.trace_mul_comm]
      _ = (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues).trace := by
          rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
      _ = ∑ v : V, (hA.eigenvalues v) ^ 2 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          simp [sq]
  rw [← htrace_sq]
  have htrace_deg : (A * A).trace = ∑ u : V, (G.degree u : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A, SimpleGraph.adjMatrix_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner : ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) *
        (if G.Adj v u then (1 : ℝ) else 0) = ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj u v
      · simp [h, h.symm]
      · simp [h]
    rw [hinner, Finset.sum_boole]
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
  rw [htrace_deg]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Trivial spectral upper bound: $\lambda_1(G)^2 + \lambda_2(G)^2 \le 2|E(G)|$ for every graph
on at least $2$ vertices. -/
@[category test, AMS 5]
theorem largest_sq_add_second_sq_le_two_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    (largestEigenvalue G (by omega)) ^ 2 + (secondLargestEigenvalue G hV) ^ 2 ≤
      2 * (G.edgeFinset.card : ℝ) := by
  rw [← sum_sq_eigenvalues₀_eq_two_mul_edges G]
  let i0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  have hpair : ({i0, i1} : Finset (Fin (Fintype.card V))) ⊆ Finset.univ := Finset.subset_univ _
  calc
    (largestEigenvalue G (by omega)) ^ 2 + (secondLargestEigenvalue G hV) ^ 2
      = ∑ i ∈ ({i0, i1} : Finset (Fin (Fintype.card V))),
          ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 := by
        rw [Finset.sum_pair hne]; rfl
    _ ≤ ∑ i : Fin (Fintype.card V), ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => sq_nonneg _)
/-- The Bollobás–Nikiforov inequality holds for the empty graph $\bot$ on $n \ge 2$ vertices. -/
@[category test, AMS 5]
theorem bollobas_nikiforov_bot {V : Type*} [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V) :
    (largestEigenvalue (⊥ : SimpleGraph V) (by omega)) ^ 2 +
        (secondLargestEigenvalue (⊥ : SimpleGraph V) hV) ^ 2 ≤
      2 * (1 - 1 / ((⊥ : SimpleGraph V).cliqueNum : ℝ)) *
        ((⊥ : SimpleGraph V).edgeFinset.card : ℝ) := by
  have hle := largest_sq_add_second_sq_le_two_mul_edges (⊥ : SimpleGraph V) hV
  have hcard : ∀ (inst : Fintype (⊥ : SimpleGraph V).edgeSet),
      (@SimpleGraph.edgeFinset V ⊥ inst).card = 0 := fun inst =>
    Finset.card_eq_zero.mpr (by ext e; simp)
  simp only [hcard, Nat.cast_zero, mul_zero] at hle ⊢
  exact hle

/-- The hypothesis $G \ne \top$ is necessary: for the complete graph $K_2$ on $2$ vertices,
$\lambda_1(K_2)^2 + \lambda_2(K_2)^2 = 2 > 1 = 2(1 - 1/\omega(K_2))|E(K_2)|$. -/
@[category test, AMS 5]
theorem bollobas_nikiforov_fails_complete_two :
    ¬ ((largestEigenvalue (⊤ : SimpleGraph (Fin 2)) (by simp)) ^ 2 +
        (secondLargestEigenvalue (⊤ : SimpleGraph (Fin 2)) (by simp)) ^ 2 ≤
      2 * (1 - 1 / ((⊤ : SimpleGraph (Fin 2)).cliqueNum : ℝ)) *
        ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ)) := by
  have hsum := sum_sq_eigenvalues₀_eq_two_mul_edges (⊤ : SimpleGraph (Fin 2))
  have hedge : ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ) = 1 := by
    norm_cast
  have hlhs : (largestEigenvalue (⊤ : SimpleGraph (Fin 2)) (by simp)) ^ 2 +
      (secondLargestEigenvalue (⊤ : SimpleGraph (Fin 2)) (by simp)) ^ 2 = 2 := by
    have hfin2 : ∑ i : Fin (Fintype.card (Fin 2)),
        (((⊤ : SimpleGraph (Fin 2)).isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 =
        (largestEigenvalue (⊤ : SimpleGraph (Fin 2)) (by simp)) ^ 2 +
          (secondLargestEigenvalue (⊤ : SimpleGraph (Fin 2)) (by simp)) ^ 2 := by
      change ∑ i : Fin 2,
        (((⊤ : SimpleGraph (Fin 2)).isHermitian_adjMatrix ℝ).eigenvalues₀ i) ^ 2 = _
      rw [Fin.sum_univ_two]
      rfl
    linarith
  have hclique : ((⊤ : SimpleGraph (Fin 2)).cliqueNum : ℝ) = 2 := by
    norm_cast
    simp [Nat.card_eq_fintype_card]
  rw [hlhs, hclique, hedge]
  norm_num

end BollobasNikiforovConjecture
