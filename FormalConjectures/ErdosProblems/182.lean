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
# Erdős Problem 182

*References:*
- [erdosproblems.com/182](https://www.erdosproblems.com/182)
- [CJMM24b] Chakraborti, D., Janzer, O., Methuku, A., and Montgomery, R., *Regular subgraphs at
  every density*. arXiv:2411.11785 (2024).
- [Er75] Erdős, P., *Some recent progress on extremal problems in graph theory*. Congr. Numer. 14
  (1975), 3-14.
- [Er78] Erdős, P., *Problems and results in combinatorial analysis and combinatorial number
  theory*. Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and
  Computing (1978), 29-40.
- [Er81] Erdős, P., *On the combinatorial problems which I would most like to see solved*.
  Combinatorica 1 (1981), 25-42.
- [JaSu23] Janzer, O. and Sudakov, B., *Resolution of the Erdős–Sauer problem on regular
  subgraphs*. Forum Math. Pi 11 (2023), Paper No. e19, 13 pp. arXiv:2204.12455.
- [PRSz95] Pyber, L., Rödl, V., and Szemerédi, E., *Dense graphs without 3-regular subgraphs*.
  J. Combin. Theory Ser. B 63 (1995), 41-54.
- [Py85] Pyber, L., *Regular subgraphs of dense graphs*. Combinatorica 5 (1985), 347-349.
-/

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos182

/--
A finite simple graph `G` has a `k`-regular subgraph if there is a subgraph `H` of `G` with a
nonempty vertex set whose coercion `H.coe` is `k`-regular.
-/
def HasKRegularSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  open scoped Classical in
  ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.coe.IsRegularOfDegree k

/--
`f k n` is the maximum number of edges in a simple graph on `n` vertices that contains no
`k`-regular subgraph.
-/
noncomputable def f (k n : ℕ) : ℕ :=
  open scoped Classical in
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ HasKRegularSubgraph G k ∧ G.edgeFinset.card = m}

/--
Let $k \ge 3$. What is the maximum number of edges that a graph on $n$ vertices can contain if it
does not have a $k$-regular subgraph? Is it $\ll n^{1 + o(1)}$?

Asked by Erdős and Sauer [Er75, Er78, Er81]. Resolved affirmatively first by Pyber [Py85] with
$O_k(n \log n)$ and sharply by Janzer and Sudakov [JaSu23] with $O_k(n \log\log n)$.
-/
@[category research solved, question, AMS 5]
theorem erdos_182 :
    ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ (f k n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + ε) := by
  sorry

/--
Janzer and Sudakov [JaSu23] resolved the Erdős–Sauer problem by showing that for every fixed
$k \ge 3$, every $n$-vertex graph without a $k$-regular subgraph has $O_k(n \log\log n)$ edges.
-/
@[category research solved, AMS 5]
theorem erdos_182.variants.janzer_sudakov :
    ∀ k : ℕ, 3 ≤ k →
      (fun n : ℕ ↦ (f k n : ℝ)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  sorry

/--
Pyber [Py85] showed that for every fixed $k \ge 3$, every $n$-vertex graph without a $k$-regular
subgraph has $O_k(n \log n)$ edges.
-/
@[category research solved, AMS 5]
theorem erdos_182.variants.pyber :
    ∀ k : ℕ, 3 ≤ k →
      (fun n : ℕ ↦ (f k n : ℝ)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  sorry

open scoped Classical in
/--
Pyber, Rödl, and Szemerédi [PRSz95] showed that there is an absolute constant $c > 0$ such that
for all sufficiently large $n$ there exists an $n$-vertex graph with at least $c n \log\log n$
edges containing no $k$-regular subgraph for any $k \ge 3$.
-/
@[category research solved, AMS 5]
theorem erdos_182.variants.pyber_rodl_szemeredi :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n),
        (∀ k : ℕ, 3 ≤ k → ¬ HasKRegularSubgraph G k) ∧
        c * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
  sorry

/--
Chakraborti, Janzer, Methuku, and Montgomery [CJMM24b] sharpened the $k$-dependence in
[JaSu23], proving $f_k(n) \le C k^2 n \log\log n$ for an absolute constant $C > 0$.
-/
@[category research solved, AMS 5]
theorem erdos_182.variants.cjmm :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ᶠ n : ℕ in atTop,
      (f k n : ℝ) ≤ C * (k : ℝ) ^ 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  sorry

/-- The complete graph $K_{k+1}$ contains a $k$-regular subgraph (namely itself). -/
@[category test, AMS 5]
theorem hasKRegularSubgraph_top_succ (k : ℕ) :
    HasKRegularSubgraph (⊤ : SimpleGraph (Fin (k + 1))) k := by
  classical
  refine ⟨⊤, ⟨⟨0, Nat.succ_pos k⟩, Set.mem_univ _⟩, ?_⟩
  intro ⟨u, hu⟩
  have h1 : ((⊤ : (⊤ : SimpleGraph (Fin (k + 1))).Subgraph).coe.neighborFinset ⟨u, hu⟩).card =
      ((Finset.univ : Finset (Fin (k + 1))).erase u).card := by
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨fun h ↦ hw.ne' (Subtype.ext h), Finset.mem_univ _⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hne, _⟩
      refine ⟨⟨w, Set.mem_univ _⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hne.symm
  have h2 : ((Finset.univ : Finset (Fin (k + 1))).erase u).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  rw [SimpleGraph.degree]
  convert h1.trans h2

/-- The empty graph on `n` vertices contains no `k`-regular subgraph for `k ≥ 1`. -/
@[category test, AMS 5]
theorem not_hasKRegularSubgraph_bot {n k : ℕ} (hk : 1 ≤ k) :
    ¬ HasKRegularSubgraph (⊥ : SimpleGraph (Fin n)) k := by
  classical
  rintro ⟨H, ⟨v, hv⟩, hreg⟩
  have hdeg : (H.coe.neighborFinset ⟨v, hv⟩).card = k := by
    have h := hreg ⟨v, hv⟩
    rw [SimpleGraph.degree] at h
    convert h
  have h0 : (H.coe.neighborFinset ⟨v, hv⟩).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact H.coe_adj_sub ⟨v, hv⟩ w hw
  omega

/-- When `n ≤ k`, every graph on `n` vertices is `k`-regular-free, so `f k n = n.choose 2`. -/
@[category test, AMS 5]
theorem f_eq_choose_two_of_le {k n : ℕ} (hn : n ≤ k) :
    f k n = n.choose 2 := by
  classical
  have hfree : ∀ G : SimpleGraph (Fin n), ¬ HasKRegularSubgraph G k := by
    rintro G ⟨H, ⟨v, hv⟩, hreg⟩
    have hdeg : (H.coe.neighborFinset ⟨v, hv⟩).card = k := by
      have h := hreg ⟨v, hv⟩
      rw [SimpleGraph.degree] at h
      convert h
    have hlt : (H.coe.neighborFinset ⟨v, hv⟩).card < Fintype.card H.verts := by
      have h := H.coe.degree_lt_card_verts ⟨v, hv⟩
      rw [SimpleGraph.degree] at h
      convert h
    have hle : Fintype.card H.verts ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
    rw [Fintype.card_fin] at hle
    omega
  have htop_mem : n.choose 2 ∈
      {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ HasKRegularSubgraph G k ∧ G.edgeFinset.card = m} := by
    refine ⟨⊤, hfree ⊤, ?_⟩
    convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    simp
  have hbdd : BddAbove
      {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ HasKRegularSubgraph G k ∧ G.edgeFinset.card = m} := by
    refine ⟨n.choose 2, ?_⟩
    rintro m ⟨G, _, rfl⟩
    simpa using G.card_edgeFinset_le_card_choose_two
  unfold f
  apply le_antisymm
  · refine csSup_le ⟨n.choose 2, htop_mem⟩ ?_
    rintro m ⟨G, _, rfl⟩
    simpa using G.card_edgeFinset_le_card_choose_two
  · exact le_csSup hbdd htop_mem

/-- On $4$ vertices, $K_4$ is $3$-regular while $K_4 - e$ has no $3$-regular subgraph, so
$f_3(4) = 5$. -/
@[category test, AMS 5]
theorem f_three_four : f 3 4 = 5 := by
  classical
  let G₀ : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}
  have hG₀_free : ¬ HasKRegularSubgraph G₀ 3 := by
    rintro ⟨H, ⟨v, hv⟩, hreg⟩
    have hdeg : (H.coe.neighborFinset ⟨v, hv⟩).card = 3 := by
      have h := hreg ⟨v, hv⟩
      rw [SimpleGraph.degree] at h
      convert h
    have hlt : (H.coe.neighborFinset ⟨v, hv⟩).card < Fintype.card H.verts := by
      have h := H.coe.degree_lt_card_verts ⟨v, hv⟩
      rw [SimpleGraph.degree] at h
      convert h
    have hle : Fintype.card H.verts ≤ 4 := by
      simpa using Fintype.card_subtype_le (p := fun x : Fin 4 ↦ x ∈ H.verts)
    have hcard : Fintype.card H.verts = 4 := by omega
    have hmem0 : (0 : Fin 4) ∈ H.verts := by
      have huniv : (Finset.univ.filter fun x : Fin 4 ↦ x ∈ H.verts) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        simpa [Fintype.card_subtype] using hcard.ge
      have h0 : (0 : Fin 4) ∈ Finset.univ.filter fun x : Fin 4 ↦ x ∈ H.verts := by
        rw [huniv]; exact Finset.mem_univ 0
      exact (Finset.mem_filter.mp h0).2
    have hdeg0 : (H.coe.neighborFinset ⟨0, hmem0⟩).card = 3 := by
      have h := hreg ⟨0, hmem0⟩
      rw [SimpleGraph.degree] at h
      convert h
    have hsub : (H.coe.neighborFinset ⟨0, hmem0⟩).image Subtype.val ⊆ G₀.neighborFinset 0 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨u, hu⟩, hwu, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hwu ⊢
      exact H.coe_adj_sub ⟨0, hmem0⟩ ⟨u, hu⟩ hwu
    have hle0 : (H.coe.neighborFinset ⟨0, hmem0⟩).card ≤ G₀.degree 0 := by
      rw [SimpleGraph.degree, ← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hG₀_deg0 : G₀.degree 0 ≤ 2 := by
      have hsub0 : G₀.neighborFinset 0 ⊆ ({2, 3} : Finset (Fin 4)) := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        fin_cases w <;> simp [G₀] at hw ⊢
      exact (Finset.card_le_card hsub0).trans (by decide)
    omega
  have htop : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
    have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 4)
    rw [Fintype.card_fin] at h
    exact h
  have hG₀_edges : G₀.edgeFinset.card = 5 := by
    have hmem : s((0 : Fin 4), (1 : Fin 4)) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
      simp
    have hdel : G₀.edgeFinset = (⊤ : SimpleGraph (Fin 4)).edgeFinset.erase s(0, 1) := by
      ext e
      simp [G₀, SimpleGraph.edgeFinset, and_comm]
    rw [hdel, Finset.card_erase_of_mem hmem, htop]
  have h5_mem : 5 ∈
      {m : ℕ | ∃ G : SimpleGraph (Fin 4), ¬ HasKRegularSubgraph G 3 ∧ G.edgeFinset.card = m} := by
    refine ⟨G₀, hG₀_free, ?_⟩
    convert hG₀_edges
  have hbdd : BddAbove
      {m : ℕ | ∃ G : SimpleGraph (Fin 4), ¬ HasKRegularSubgraph G 3 ∧ G.edgeFinset.card = m} := by
    refine ⟨6, ?_⟩
    rintro m ⟨G, _, rfl⟩
    have h := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin] at h
    exact h
  unfold f
  apply le_antisymm
  · refine csSup_le ⟨5, h5_mem⟩ ?_
    rintro m ⟨G, hfree, rfl⟩
    have hne : G ≠ ⊤ := fun h ↦ hfree (h ▸ hasKRegularSubgraph_top_succ 3)
    have hss : G.edgeFinset ⊂ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeFinset_mono le_top, ?_⟩
      intro heq
      exact hne (SimpleGraph.edgeFinset_inj.mp heq)
    have hlt : G.edgeFinset.card < (⊤ : SimpleGraph (Fin 4)).edgeFinset.card :=
      Finset.card_lt_card hss
    have htop' : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
      convert htop
    omega
  · exact le_csSup hbdd h5_mem

end Erdos182
