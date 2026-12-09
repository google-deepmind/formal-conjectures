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
# Erdős Problem 712

*References:*
- [erdosproblems.com/712](https://www.erdosproblems.com/712)
- [Er81] Erdős, P., On the combinatorial problems which I would most like to see solved.
  Combinatorica (1981), 25-42.
-/

@[expose] public section

namespace Erdos712

open Filter Asymptotics
open scoped Topology

def erdos_712.answer : ℕ → ℕ → ℝ := sorry

/--
Determine, for any $k>r>2$, the limiting value as $n\to\infty$ of
$$\frac{\mathrm{ex}_r(n,K_k^r)}{\binom{n}{r}},$$
where $\mathrm{ex}_r(n,K_k^r)$ is the largest number of $r$-edges which can placed on $n$ vertices
so that there exists no set of $k$ vertices which is covered by all $\binom{k}{r}$ possible
$r$-edges.
-/
@[category research open, question value, AMS 5]
theorem erdos_712 :
    ∀ k r : ℕ, 2 < r → r < k →
      Tendsto (fun n ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 (erdos_712.answer k r)) := by
  sorry


/-- The normalized extremal numbers have a limit in $[0,1]$. This existence result does
not determine the value asked for in Erdős Problem 712. -/
@[category textbook, AMS 5]
theorem erdos_712.variants.limit_exists (r k : ℕ) :
    ∃ π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 π) := by
  -- averaging over deleted vertices: `(n + 1 - r) ex(n + 1) ≤ (n + 1) ex(n)`
  have step : ∀ n, (n + 1 - r) * Hypergraph.cliqueExtremalNumber (n + 1) r k ≤
      (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by
    intro n
    classical
    -- every admissible family on `n + 1` vertices satisfies the averaging bound
    have key : ∀ H : Finset (Finset (Fin (n + 1))),
        H ⊆ (Finset.univ : Finset (Fin (n + 1))).powersetCard r →
        ¬ H.ContainsCompleteHypergraph r k →
        (n + 1 - r) * H.card ≤ (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by
      intro H hHsub hHfree
      -- deleting a vertex `v` leaves an admissible family on `n` vertices
      have hdel : ∀ v : Fin (n + 1),
          (H.filter fun e ↦ v ∉ e).card ≤ Hypergraph.cliqueExtremalNumber n r k := by
        intro v
        set G : Finset (Finset (Fin n)) := ((Finset.univ : Finset (Fin n)).powersetCard r).filter
          fun f ↦ f.map v.succAboveEmb ∈ H with hG
        rw [Hypergraph.cliqueExtremalNumber, Hypergraph.extremalNumber]
        refine le_trans ?_ (Finset.le_sup (f := Finset.card) (b := G) ?_)
        swap
        · refine (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).2
            ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
          rintro ⟨S, hS, hSG⟩
          refine hHfree ⟨S.map v.succAboveEmb, by rw [Finset.card_map, hS], ?_⟩
          rw [Finset.powersetCard_map]
          intro e he
          rw [Finset.mem_map] at he
          obtain ⟨T, hT, rfl⟩ := he
          have := hSG hT
          rw [hG, Finset.mem_filter] at this
          exact this.2
        refine Finset.card_le_card_of_surjOn (fun f ↦ f.map v.succAboveEmb) ?_
        intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        obtain ⟨heH, hve⟩ := he
        have hmap : (Finset.univ.filter fun y ↦ v.succAbove y ∈ e).map v.succAboveEmb = e := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.coe_succAboveEmb]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact hy
          · intro hx
            obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (fun h : x = v ↦ hve (h ▸ hx))
            exact ⟨y, hx, rfl⟩
        refine ⟨Finset.univ.filter fun y ↦ v.succAbove y ∈ e, ?_, hmap⟩
        rw [Finset.mem_coe, hG, Finset.mem_filter, hmap, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, heH⟩
        rw [← Finset.card_map v.succAboveEmb, hmap]
        exact (Finset.mem_powersetCard.1 (hHsub heH)).2
      -- double counting
      have hsum : ∑ v : Fin (n + 1), (H.filter fun e ↦ v ∉ e).card = (n + 1 - r) * H.card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        have : ∀ e ∈ H, (∑ v : Fin (n + 1), if v ∉ e then 1 else 0) = n + 1 - r := by
          intro e he
          rw [← Finset.card_filter, Finset.filter_not, Finset.filter_mem_eq_inter,
            Finset.univ_inter, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin,
            (Finset.mem_powersetCard.1 (hHsub he)).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      calc (n + 1 - r) * H.card = ∑ v : Fin (n + 1), (H.filter fun e ↦ v ∉ e).card := hsum.symm
        _ ≤ ∑ _v : Fin (n + 1), Hypergraph.cliqueExtremalNumber n r k :=
            Finset.sum_le_sum fun v _ ↦ hdel v
        _ = (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hgen : ∀ s : Finset (Finset (Finset (Fin (n + 1)))),
        (∀ H ∈ s, H ⊆ (Finset.univ : Finset (Fin (n + 1))).powersetCard r ∧
          ¬ H.ContainsCompleteHypergraph r k) →
        (n + 1 - r) * s.sup Finset.card ≤ (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by
      intro s hs
      rcases Finset.eq_empty_or_nonempty s with h | h
      · rw [h, Finset.sup_empty, bot_eq_zero, mul_zero]
        exact Nat.zero_le _
      · obtain ⟨H, hH, hsup⟩ := Finset.exists_mem_eq_sup _ h Finset.card
        rw [hsup]
        exact key H (hs H hH).1 (hs H hH).2
    rw [Hypergraph.cliqueExtremalNumber, Hypergraph.extremalNumber]
    refine hgen _ fun H hH ↦ ?_
    have hH' := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).1 hH
    exact ⟨Finset.mem_powerset.1 hH'.1, hH'.2⟩
  set a : ℕ → ℝ := fun n ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r with ha
  -- the extremal number never exceeds the number of `r`-subsets
  have hle : ∀ n, Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r := by
    intro n
    rw [Hypergraph.cliqueExtremalNumber, Hypergraph.extremalNumber]
    refine Finset.sup_le fun H hH ↦ ?_
    have hH' := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).1 hH
    calc H.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card :=
          Finset.card_le_card (Finset.mem_powerset.1 hH'.1)
      _ = n.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have ha01 : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast hle n) (Nat.cast_nonneg _)⟩
  -- from dimension `r` on, the normalized extremal numbers are non-increasing
  have hstep : ∀ n, r ≤ n → a (n + 1) ≤ a n := by
    intro n hn
    have h1 := step n
    have h2 := Nat.choose_mul_succ_eq n r
    have hC0 : 0 < n.choose r := Nat.choose_pos hn
    have hC1 : 0 < (n + 1).choose r := Nat.choose_pos (by omega)
    have hnat : Hypergraph.cliqueExtremalNumber (n + 1) r k * n.choose r ≤
        Hypergraph.cliqueExtremalNumber n r k * (n + 1).choose r := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos n)
      calc Hypergraph.cliqueExtremalNumber (n + 1) r k * n.choose r * (n + 1)
          = (n + 1 - r) * Hypergraph.cliqueExtremalNumber (n + 1) r k * (n + 1).choose r := by
            rw [mul_assoc, h2]; ring
        _ ≤ (n + 1) * Hypergraph.cliqueExtremalNumber n r k * (n + 1).choose r :=
            Nat.mul_le_mul_right _ h1
        _ = Hypergraph.cliqueExtremalNumber n r k * (n + 1).choose r * (n + 1) := by ring
    simp only [ha]
    rw [div_le_div_iff₀ (by exact_mod_cast hC1) (by exact_mod_cast hC0)]
    exact_mod_cast hnat
  set b : ℕ → ℝ := fun m ↦ a (m + r) with hb
  have hanti : Antitone b := antitone_nat_of_succ_le fun m ↦ by
    simp only [hb]
    rw [show m + 1 + r = m + r + 1 by ring]
    exact hstep (m + r) (by omega)
  have hbdd : BddBelow (Set.range b) := ⟨0, by
    rintro _ ⟨m, rfl⟩
    exact (ha01 (m + r)).1⟩
  refine ⟨⨅ m, b m, ⟨le_ciInf fun m ↦ (ha01 (m + r)).1,
    (ciInf_le hbdd 0).trans (ha01 (0 + r)).2⟩, ?_⟩
  exact (tendsto_add_atTop_iff_nat r).1 (tendsto_atTop_ciInf hanti hbdd)


/-- Turán's theorem gives the graph case:
$\mathrm{ex}_2(n,K_k)/\binom{n}{2}\to 1-1/(k-1)$. -/
@[category research solved, AMS 5]
theorem erdos_712.variants.graph_case (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n.choose 2)
      atTop (𝓝 (1 - 1 / ((k : ℝ) - 1))) := by
  sorry

/-- With denominator $n^2$, Turán's graph limit is
$\frac12(1-1/(k-1))$. The factor $\frac12$ comes from the normalization. -/
@[category research solved, AMS 5]
theorem erdos_712.variants.graph_case_div_sq (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 ((1 / 2) * (1 - 1 / ((k : ℝ) - 1)))) := by
  sorry

end Erdos712
