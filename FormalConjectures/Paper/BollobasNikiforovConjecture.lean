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

*References:*
* [BN07] Bollobás, B. and Nikiforov, V. (2007). "Cliques and the spectral radius."
  *J. Combin. Theory Ser. B* 97(5), pp. 859--865.
* [LNW21] Lin, H., Ning, B. and Wu, B. (2021). "Eigenvalues and triangles in graphs."
  *Combin. Probab. Comput.* 30(2), pp. 258--270.
  [arXiv:1910.12474](https://arxiv.org/abs/1910.12474)
* [Gi26] Giacomelli, P. (2026). "The Bollobás–Nikiforov inequality for complete multipartite
  graphs, with remarks on the K_4-free case."
  [arXiv:2603.26379](https://arxiv.org/abs/2603.26379)
* [MathWorld](https://mathworld.wolfram.com/Bollobas-NikiforovConjecture.html)
-/

@[expose] public section

open SimpleGraph

namespace BollobasNikiforovConjecture

/--
The `i`-th largest eigenvalue (0-indexed) of the adjacency matrix of a finite simple graph `G`
on `Fin n`.
-/
noncomputable def adjEigenvalue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

/--
**The Bollobás–Nikiforov conjecture (Bollobás and Nikiforov [BN07]).**

For every finite non-complete simple graph `G` on `n ≥ 2` vertices with clique number
`ω = G.cliqueNum ≥ 2`, the two largest adjacency eigenvalues `λ₁ ≥ λ₂` satisfy
`λ₁² + λ₂² ≤ 2 (ω - 1) / ω · |E(G)|`.
-/
@[category research open, AMS 5 15]
theorem bollobas_nikiforov_conjecture :
    ∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G ≠ ⊤ → 2 ≤ G.cliqueNum →
      adjEigenvalue G ⟨0, by omega⟩ ^ 2 + adjEigenvalue G ⟨1, by omega⟩ ^ 2 ≤
        (2 * ((G.cliqueNum : ℝ) - 1) / (G.cliqueNum : ℝ)) * (G.edgeFinset.card : ℝ) := by
  sorry

/--
**Lin–Ning–Wu (2021): the Bollobás–Nikiforov conjecture holds for triangle-free graphs (`ω = 2`).**

For every finite triangle-free graph `G` on `n ≥ 2` vertices,
`λ₁² + λ₂² ≤ |E(G)|`.

*Reference:* [LNW21] ([arXiv:1910.12474](https://arxiv.org/abs/1910.12474)).
-/
@[category research solved, AMS 5 15]
theorem bollobas_nikiforov_conjecture.variants.triangle_free :
    ∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      adjEigenvalue G ⟨0, by omega⟩ ^ 2 + adjEigenvalue G ⟨1, by omega⟩ ^ 2 ≤
        (G.edgeFinset.card : ℝ) := by
  sorry

@[category test, AMS 5 15]
theorem adjEigenvalue_antitone {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) (hij : i ≤ j) :
    adjEigenvalue G j ≤ adjEigenvalue G i :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀_antitone hij

@[category test, AMS 5 15]
theorem empty_graph_adjEigenvalue_zero (n : ℕ) (i : Fin n) :
    adjEigenvalue (⊥ : SimpleGraph (Fin n)) i = 0 := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hzero : (⊥ : SimpleGraph (Fin n)).adjMatrix ℝ = 0 := by
    ext a b; simp [SimpleGraph.adjMatrix]
  have hmem := ((⊥ : SimpleGraph (Fin n)).isHermitian_adjMatrix ℝ).eigenvalues_mem_spectrum_real
    (Fintype.equivOfCardEq (Fintype.card_fin _) (i.cast (Fintype.card_fin n).symm))
  rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at hmem
  have hspec : spectrum ℝ ((⊥ : SimpleGraph (Fin n)).adjMatrix ℝ) = spectrum ℝ (0 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hzero]
  rw [hspec] at hmem
  exact spectrum.zero_eq.subset hmem

end BollobasNikiforovConjecture
