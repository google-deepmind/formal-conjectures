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
# Brouwer's conjecture on sums of Laplacian eigenvalues

*References:*
* [BH08] Brouwer, A. E. and Haemers, W. H. (2008). "A lower bound for the Laplacian eigenvalues
  of a graph — proof of a conjecture by Guo." *Linear Algebra Appl.* 429(8-9), pp. 2131--2135.
* [HMT10] Haemers, W. H., Mohammadian, A. and Tayfeh-Rezaie, B. (2010). "On the sum of Laplacian
  eigenvalues of graphs." *Linear Algebra Appl.* 432(9), pp. 2214--2221.
* [CC26] Cui, Y. and Chen, X. (2026). "Characterizing the equality case in Brouwer's inequality
  for Laplacian eigenvalues." [arXiv:2607.17293](https://arxiv.org/abs/2607.17293)
-/

@[expose] public section

open SimpleGraph

namespace BrouwerConjecture

/--
The sum of the `k` largest eigenvalues of the combinatorial Laplacian `L(G) = D(G) - A(G)` of
a finite simple graph `G` on `Fin n`.
-/
noncomputable def laplacianTopKSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card (Fin n)) with i.val < k,
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ i

/--
**Brouwer's conjecture (Brouwer 1996 / Brouwer–Haemers [BH08]).**

For every finite simple graph `G` on `n` vertices and every integer `1 ≤ k ≤ n`, the sum of
the `k` largest eigenvalues of the combinatorial Laplacian `L(G)` is at most
`|E(G)| + (k + 1).choose 2`.
-/
@[category research open, AMS 5 15]
theorem brouwer_conjecture :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        laplacianTopKSum G k ≤ (G.edgeFinset.card : ℝ) + ((k + 1).choose 2 : ℝ) := by
  sorry

/--
**Haemers–Mohammadian–Tayfeh-Rezaie (2010): Brouwer's conjecture holds for `k = 2`.**

*Reference:* [HMT10].
-/
@[category research solved, AMS 5 15]
theorem brouwer_conjecture.variants.k_eq_two :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        laplacianTopKSum G 2 ≤ (G.edgeFinset.card : ℝ) + 3 := by
  sorry

/--
**Haemers–Mohammadian–Tayfeh-Rezaie (2010): Brouwer's conjecture holds for all trees.**

*Reference:* [HMT10].
-/
@[category research solved, AMS 5 15]
theorem brouwer_conjecture.variants.trees :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTree →
        laplacianTopKSum G k ≤ (G.edgeFinset.card : ℝ) + ((k + 1).choose 2 : ℝ) := by
  sorry

@[category test, AMS 5 15]
theorem brouwer_empty_graph (n k : ℕ) :
    laplacianTopKSum (⊥ : SimpleGraph (Fin n)) k ≤
      ((⊥ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) + ((k + 1).choose 2 : ℝ) := by
  have hzero : (⊥ : SimpleGraph (Fin n)).lapMatrix ℝ = 0 := by
    ext i j
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  have heig : ∀ i, ((⊥ : SimpleGraph (Fin n)).isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ i = 0 := by
    intro i
    have : Nonempty (Fin n) := ⟨i.cast (Fintype.card_fin n)⟩
    have hmem := ((⊥ : SimpleGraph (Fin n)).isHermitian_lapMatrix (R := ℝ)).eigenvalues_mem_spectrum_real
      (Fintype.equivOfCardEq (Fintype.card_fin _) i)
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at hmem
    have hspec : spectrum ℝ ((⊥ : SimpleGraph (Fin n)).lapMatrix ℝ) = spectrum ℝ (0 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hzero]
    rw [hspec] at hmem
    exact spectrum.zero_eq.subset hmem
  simp only [laplacianTopKSum, heig, Finset.sum_const_zero]
  positivity

end BrouwerConjecture
