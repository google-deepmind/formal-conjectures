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
# Wood's fractional bound in terms of the Hadwiger number

The *Hadwiger number* `had(G)` of a graph `G` is the largest `t` such that the complete graph
$K_t$ is a minor of `G`. Hadwiger's conjecture asserts that $\chi(G) \le \mathrm{had}(G)$.

Reed and Seymour proved the fractional relaxation $\chi_f(G) \le 2\,\mathrm{had}(G)$, and asked
whether the factor $2$ can be removed. The original *fractional Hadwiger conjecture*, that
$\chi_f(G) \le \mathrm{had}(G)$ for every graph $G$, where $\chi_f$ is the fractional chromatic
number, is false: there are finite simple graphs with $\mathrm{had}(G) < \chi_f(G)$.
Wood's Conjecture B asks whether $\chi_f(G) \le \tfrac{3}{2}\,\mathrm{had}(G)$ for every
finite graph $G$.

*References:*
* [Open Problem Garden] *Fractional Hadwiger*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/fractional_hadwiger)
* [Woo26] Wood, D. R. (2026). "Hadwiger's Conjecture and Chordal Partitions."
  [arXiv:2612.31855](https://arxiv.org/abs/2612.31855), Conjecture B.
* [OAI26] OpenAI (2026). "A counterexample to Hadwiger's conjecture." Corollary 1.2.
  [GitHub](https://github.com/openai/math/blob/main/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf)
* [RS98] Reed, B. and Seymour, P. (1998). "Fractional colouring and Hadwiger's conjecture."
  *Journal of Combinatorial Theory, Series B* 74, 147–152.
-/

@[expose] public section

open SimpleGraph

namespace FractionalHadwigerConjecture

/--
`H` is a **minor** of `G` if there are pairwise disjoint, nonempty *branch sets* in `G`, one for
each vertex of `H`, each inducing a connected subgraph, such that any two branch sets
corresponding to adjacent vertices of `H` are joined by an edge of `G`.
-/
def IsMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (B w).Nonempty) ∧
    (∀ w, (G.induce (B w)).Connected) ∧
    (∀ w w', w ≠ w' → Disjoint (B w) (B w')) ∧
    (∀ w w', H.Adj w w' → ∃ u ∈ B w, ∃ v ∈ B w', G.Adj u v)

/-- The **Hadwiger number** `had(G)`: the largest `t ≤ |V|` such that `K_t` is a minor of `G`. -/
noncomputable def hadwigerNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.findGreatest (fun t => IsMinor (⊤ : SimpleGraph (Fin t)) G) (Fintype.card V)

/--
**Wood's Conjecture B** ([Woo26]).

For every finite graph $G$, the fractional chromatic number of $G$ is at most $\tfrac{3}{2}$
times the Hadwiger number of $G$.
-/
@[category research open, AMS 5]
theorem fractional_hadwiger_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.fractionalChromaticNumber ≤ (3 / 2 : ℝ) * hadwigerNumber G := by
  sorry

/-- Every graph is a minor of itself, using singleton branch sets. -/
@[category test, AMS 5]
theorem isMinor_self {V : Type*} (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨fun v => {v}, fun _ => ⟨_, rfl⟩, fun _ => ?_, ?_, ?_⟩
  · exact SimpleGraph.Connected.of_subsingleton
  · intro w w' h
    exact Set.disjoint_singleton.mpr h
  · intro w w' h
    exact ⟨w, rfl, w', rfl, h⟩

/-- If `K_t` is a minor of a finite graph `G`, then `t ≤ |V(G)|`. -/
@[category test, AMS 5]
theorem le_card_of_complete_isMinor {V : Type*} [Fintype V] {t : ℕ} (G : SimpleGraph V)
    (h : IsMinor (⊤ : SimpleGraph (Fin t)) G) : t ≤ Fintype.card V := by
  classical
  obtain ⟨B, hne, -, hdisj, -⟩ := h
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne'
    exact Set.disjoint_left.mp (hdisj a b hne') (hf a) (hab ▸ hf b)
  simpa using Fintype.card_le_of_injective f hinj

/-- The complete graph is a minor of itself, so `had(K_n) = n`. -/
@[category test, AMS 5]
theorem hadwigerNumber_complete (n : ℕ) :
    hadwigerNumber (⊤ : SimpleGraph (Fin n)) = n := by
  classical
  unfold hadwigerNumber
  simp only [Fintype.card_fin]
  apply le_antisymm (Nat.findGreatest_le _)
  exact Nat.le_findGreatest le_rfl (isMinor_self _)

/-- The fractional chromatic number of the complete graph `K_n` is `n`. -/
@[category test, AMS 5]
theorem fractionalChromaticNumber_complete (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).fractionalChromaticNumber = n := by
  classical
  apply le_antisymm
  · simpa using (⊤ : SimpleGraph (Fin n)).fractionalChromaticNumber_le_card
  · -- every fractional colouring of `K_n` uses total weight at least `n`
    unfold SimpleGraph.fractionalChromaticNumber
    apply le_csInf (SimpleGraph.fractionalColoringWeights_nonempty _)
    rintro t ⟨w, hw, rfl⟩
    -- an independent set of a complete graph has at most one vertex
    have hsmall : ∀ S : Finset (Fin n), w S ≠ 0 → S.card ≤ 1 := by
      intro S hS
      have := hw.indep S hS
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      exact this ha hb hab (by simp [hab])
    calc (n : ℝ) = ∑ v : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ v : Fin n, ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => v ∈ S), w S :=
          Finset.sum_le_sum fun v _ => hw.cover v
      _ = ∑ S : Finset (Fin n), ∑ v : Fin n, (if v ∈ S then w S else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ S : Finset (Fin n), (S.card : ℝ) * w S := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter]
          simp
      _ ≤ ∑ S : Finset (Fin n), w S := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hS : w S = 0
          · simp [hS]
          · have := hsmall S hS
            have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast this
            nlinarith [hw.nonneg S]

/-- Wood's Conjecture B holds for complete graphs. -/
@[category test, AMS 5]
theorem fractional_hadwiger_complete (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).fractionalChromaticNumber ≤
      (3 / 2 : ℝ) * hadwigerNumber (⊤ : SimpleGraph (Fin n)) := by
  rw [fractionalChromaticNumber_complete, hadwigerNumber_complete]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end FractionalHadwigerConjecture
