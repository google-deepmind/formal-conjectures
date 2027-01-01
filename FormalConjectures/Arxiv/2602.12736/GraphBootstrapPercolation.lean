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
# Maximum running times in graph bootstrap percolation

David Fabian, Patrick Morris and Tibor Szabó,
*Graph bootstrap percolation — a discovery of slowness*.

Given a fixed infection rule graph $H$ and a starting graph $G$ on vertex set $V$, the
$H$-bootstrap percolation process $(G_t)_{t \ge 0}$ starts at $G_0 = G$ and in each parallel round
infects every missing edge $e$ of $K_V$ that completes a copy of $H$ in $G_t + e$. For finite $G$,
the process stabilizes in finitely many rounds, giving the running time $\tau_H(G)$ and the
maximum running time $M_H(n) = \max\{\tau_H(G) : |V(G)| = n\}$.

*References:*
- [arXiv:2602.12736v2](https://arxiv.org/abs/2602.12736v2) (Conjecture 2.5 and Conjecture 8.5)
- [arXiv:2602.12736v2 PDF](https://arxiv.org/pdf/2602.12736v2)
-/

@[expose] public section

namespace Arxiv.«2602.12736»

open SimpleGraph Filter Topology Asymptotics

/-- One parallel round of the $H$-bootstrap percolation process on $G$.
Two vertices $u, v$ are adjacent after one round if they are already adjacent in $G$, or if
$\{u, v\}$ is the unique missing edge of some copy of $H$ on the vertex set of $G$. -/
def bootstrapStep {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : SimpleGraph V where
  Adj u v :=
    G.Adj u v ∨
      ∃ (f : W ↪ V) (a b : W), H.Adj a b ∧ f a = u ∧ f b = v ∧
        ∀ x y : W, H.Adj x y → s(x, y) ≠ s(a, b) → G.Adj (f x) (f y)
  symm.symm u v h := by
    rcases h with h | ⟨f, a, b, hab, ha, hb, hrest⟩
    · exact Or.inl (G.symm.symm u v h)
    · exact Or.inr ⟨f, b, a, H.symm.symm a b hab, hb, ha, fun x y hxy hne =>
        hrest x y hxy (by simpa [Sym2.eq_swap] using hne)⟩
  loopless.irrefl u h := by
    rcases h with h | ⟨f, a, b, hab, ha, hb, _⟩
    · exact G.loopless.irrefl u h
    · exact H.ne_of_adj hab (f.injective (ha.trans hb.symm))

/-- The $t$-th graph $G_t$ in the $H$-bootstrap percolation process starting from $G$. -/
def bootstrapIter {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (t : ℕ) :
    SimpleGraph V :=
  (bootstrapStep H)^[t] G

/-- The running time (stabilization time) $\tau_H(G) = \min\{t \in \mathbb{N} : G_t = G_{t+1}\}$
of the $H$-bootstrap percolation process on $G$. -/
noncomputable def runningTime {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | bootstrapIter H G t = bootstrapIter H G (t + 1)}

/-- The maximum running time $M_H(n) = \max\{\tau_H(G) : G \text{ is an } n\text{-vertex graph}\}$
of the $H$-bootstrap percolation process on $n$ vertices. -/
noncomputable def maxRunningTime {W : Type*} (H : SimpleGraph W) (n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), runningTime H G = t}

@[category API, AMS 5]
theorem le_bootstrapStep {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    G ≤ bootstrapStep H G :=
  fun _ _ h => Or.inl h

@[category API, AMS 5]
theorem bootstrapStep_mono {W V : Type*} (H : SimpleGraph W) :
    Monotone (bootstrapStep H (V := V)) := by
  intro G₁ G₂ hle u v h
  rcases h with h | ⟨f, a, b, hab, ha, hb, hrest⟩
  · exact Or.inl (hle h)
  · exact Or.inr ⟨f, a, b, hab, ha, hb, fun x y hxy hne => hle (hrest x y hxy hne)⟩

@[category API, AMS 5]
theorem bootstrapIter_zero {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    bootstrapIter H G 0 = G := rfl

@[category API, AMS 5]
theorem bootstrapIter_succ {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (t : ℕ) :
    bootstrapIter H G (t + 1) = bootstrapStep H (bootstrapIter H G t) :=
  Function.iterate_succ_apply' (bootstrapStep H) t G

@[category API, AMS 5]
theorem bootstrapIter_mono {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    Monotone (bootstrapIter H G) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [bootstrapIter_succ]
  exact le_bootstrapStep H _

@[category API, AMS 5]
theorem bootstrapIter_eq_of_stabilizes {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    {t : ℕ} (ht : bootstrapIter H G t = bootstrapIter H G (t + 1)) :
    ∀ k, t ≤ k → bootstrapIter H G k = bootstrapIter H G t := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [bootstrapIter_succ, ih, ← bootstrapIter_succ, ← ht]

open scoped Classical in
@[category API, AMS 5]
theorem exists_bootstrapIter_stabilizes {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    ∃ t ≤ Fintype.card (Sym2 V), bootstrapIter H G t = bootstrapIter H G (t + 1) := by
  by_contra h
  push Not at h
  have hcard : ∀ t ≤ Fintype.card (Sym2 V) + 1,
      t ≤ (bootstrapIter H G t).edgeFinset.card := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      have hs : s ≤ Fintype.card (Sym2 V) := Nat.le_of_succ_le_succ ht
      have hle : bootstrapIter H G s ≤ bootstrapIter H G (s + 1) :=
        bootstrapIter_mono H G (Nat.le_succ s)
      have hne : bootstrapIter H G s ≠ bootstrapIter H G (s + 1) := h s hs
      have hsub : (bootstrapIter H G s).edgeFinset ⊂ (bootstrapIter H G (s + 1)).edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun heq => hne ?_⟩
        · rw [mem_edgeFinset] at he ⊢
          exact edgeSet_mono hle he
        · apply edgeSet_inj.mp
          ext e
          simpa only [mem_edgeFinset] using Finset.ext_iff.mp heq e
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.le_trans hs (Nat.le_succ _)))
        (Finset.card_lt_card hsub))
  have h1 := hcard (Fintype.card (Sym2 V) + 1) le_rfl
  have h2 : (bootstrapIter H G (Fintype.card (Sym2 V) + 1)).edgeFinset.card ≤
      Fintype.card (Sym2 V) := Finset.card_le_univ _
  omega

@[category API, AMS 5]
theorem runningTime_stabilizes {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    bootstrapIter H G (runningTime H G) = bootstrapIter H G (runningTime H G + 1) := by
  obtain ⟨t, _, ht⟩ := exists_bootstrapIter_stabilizes H G
  exact Nat.sInf_mem (s := {t : ℕ | bootstrapIter H G t = bootstrapIter H G (t + 1)}) ⟨t, ht⟩

@[category API, AMS 5]
theorem runningTime_le_card_sym2 {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    runningTime H G ≤ Fintype.card (Sym2 V) := by
  obtain ⟨t, htle, ht⟩ := exists_bootstrapIter_stabilizes H G
  exact (Nat.sInf_le ht).trans htle

@[category API, AMS 5]
theorem runningTime_le_maxRunningTime {W : Type*} (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    runningTime H G ≤ maxRunningTime H n := by
  apply le_csSup
  · refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro t ⟨G', rfl⟩
    exact runningTime_le_card_sym2 H G'
  · exact ⟨G, rfl⟩

@[category API, AMS 5]
theorem exists_runningTime_eq_maxRunningTime {W : Type*} (H : SimpleGraph W) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), runningTime H G = maxRunningTime H n := by
  have hne : {t : ℕ | ∃ G : SimpleGraph (Fin n), runningTime H G = t}.Nonempty :=
    ⟨runningTime H ⊥, ⊥, rfl⟩
  have hbdd : BddAbove {t : ℕ | ∃ G : SimpleGraph (Fin n), runningTime H G = t} := by
    refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro t ⟨G, rfl⟩
    exact runningTime_le_card_sym2 H G
  exact Nat.sSup_mem hne hbdd

@[category test, AMS 5]
theorem bootstrapStep_top {W V : Type*} (H : SimpleGraph W) :
    bootstrapStep H (⊤ : SimpleGraph V) = ⊤ :=
  le_antisymm le_top (le_bootstrapStep H ⊤)

@[category test, AMS 5]
theorem runningTime_top {W V : Type*} (H : SimpleGraph W) :
    runningTime H (⊤ : SimpleGraph V) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  simp [bootstrapIter_zero, bootstrapIter_succ, bootstrapStep_top]

@[category test, AMS 5]
theorem maxRunningTime_zero {W : Type*} (H : SimpleGraph W) :
    maxRunningTime H 0 = 0 := by
  obtain ⟨G, hG⟩ := exists_runningTime_eq_maxRunningTime H 0
  rw [← hG]
  have htop : G = ⊤ := Subsingleton.elim G ⊤
  rw [htop, runningTime_top]

@[category test, AMS 5]
theorem maxRunningTime_one {W : Type*} (H : SimpleGraph W) :
    maxRunningTime H 1 = 0 := by
  obtain ⟨G, hG⟩ := exists_runningTime_eq_maxRunningTime H 1
  rw [← hG]
  have htop : G = ⊤ := by
    ext u v
    simp [Subsingleton.elim u v]
  rw [htop, runningTime_top]

@[category test, AMS 5]
theorem bootstrapStep_bot_K5 {V : Type*} :
    bootstrapStep (⊤ : SimpleGraph (Fin 5)) (⊥ : SimpleGraph V) = ⊥ := by
  ext u v
  simp only [bootstrapStep, bot_adj, false_or, iff_false, not_exists, not_and]
  intro f a b _ _ _ hrest
  have h : ∃ c : Fin 5, c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> decide
  obtain ⟨c, hca, hcb⟩ := h
  exact hrest a c hca.symm (by simp [hcb, hca])

@[category test, AMS 5]
theorem runningTime_K3_pathGraph_three :
    runningTime (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) = 1 := by
  have hstep : bootstrapStep (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) = ⊤ := by
    ext u v
    simp only [bootstrapStep, top_adj]
    refine ⟨fun h => ?_, fun huv => ?_⟩
    · rcases h with h | ⟨f, a, b, hab, ha, hb, _⟩
      · exact (pathGraph 3).ne_of_adj h
      · exact fun heq => hab (f.injective (ha.trans (heq.trans hb.symm)))
    · fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact Or.inl (by simp [pathGraph_adj])
      · refine Or.inr ⟨Equiv.refl (Fin 3) |>.toEmbedding, 0, 2, by decide, rfl, rfl, ?_⟩
        intro x y hxy hne
        fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
      · exact Or.inl (by simp [pathGraph_adj])
      · exact absurd rfl huv
      · exact Or.inl (by simp [pathGraph_adj])
      · refine Or.inr ⟨Equiv.refl (Fin 3) |>.toEmbedding, 2, 0, by decide, rfl, rfl, ?_⟩
        intro x y hxy hne
        fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
      · exact Or.inl (by simp [pathGraph_adj])
      · exact absurd rfl huv
  have h0 : bootstrapIter (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) 0 ≠
      bootstrapIter (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) 1 := by
    rw [bootstrapIter_zero, bootstrapIter_succ, bootstrapIter_zero, hstep]
    intro heq
    have h02 : (pathGraph 3).Adj 0 2 := by
      rw [heq]
      decide
    simp [pathGraph_adj] at h02
  have h1 : bootstrapIter (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) 1 =
      bootstrapIter (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) 2 := by
    simp only [bootstrapIter_succ, bootstrapIter_zero, hstep, bootstrapStep_top]
  apply le_antisymm
  · exact Nat.sInf_le h1
  · refine le_csInf ⟨1, h1⟩ fun t ht => Nat.pos_of_ne_zero fun ht0 => ?_
    rw [Set.mem_ofPred_eq, ht0] at ht
    exact h0 ht

/-- Conjecture 2.5 of Fabian, Morris and Szabó (originally due to Bollobás, Przykucki,
Riordan and Sahasrabudhe): the maximum running time for the $K_5$-bootstrap percolation
process satisfies $M_{K_5}(n) = o(n^2)$. -/
@[category research open, AMS 5]
theorem maxRunningTime_K5_isLittleO :
    (fun n : ℕ => (maxRunningTime (⊤ : SimpleGraph (Fin 5)) n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

/-- Conjecture 8.5 (first assertion) of Fabian, Morris and Szabó: the maximum running time for
the $K_{3,3}$-bootstrap percolation process satisfies $M_{K_{3,3}}(n) = n^{3/2 + o(1)}$, i.e.,
$\lim_{n \to \infty} \frac{\log M_{K_{3,3}}(n)}{\log n} = \frac{3}{2}$. -/
@[category research open, AMS 5]
theorem maxRunningTime_K33_exponent :
    Tendsto
      (fun n : ℕ =>
        Real.log (maxRunningTime (completeBipartiteGraph (Fin 3) (Fin 3)) n : ℝ) /
          Real.log (n : ℝ))
      atTop (𝓝 (3 / 2 : ℝ)) := by
  sorry

/-- Conjecture 8.5 (second assertion) of Fabian, Morris and Szabó: the maximum running time
for the $Q_3$-bootstrap percolation process satisfies $M_{Q_3}(n) = n^{3/2 + o(1)}$, i.e.,
$\lim_{n \to \infty} \frac{\log M_{Q_3}(n)}{\log n} = \frac{3}{2}$. -/
@[category research open, AMS 5]
theorem maxRunningTime_Q3_exponent :
    Tendsto
      (fun n : ℕ =>
        Real.log (maxRunningTime (hypercube 3) n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (3 / 2 : ℝ)) := by
  sorry

end Arxiv.«2602.12736»
