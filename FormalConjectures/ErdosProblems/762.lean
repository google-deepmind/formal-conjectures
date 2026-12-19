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
# Erdős Problem 762

*References:*
- [erdosproblems.com/762](https://www.erdosproblems.com/762)
- [EGS90] Erdős, Paul and Gimbel, John and Straight, H. Joseph, *Chromatic number versus
  cochromatic number in graphs with bounded clique number*. European J. Combin. (1990), 235-240.
- [St24b] R. Steiner, *On the difference between the chromatic and cochromatic number*.
  arXiv:2408.02400 (2024).
-/

@[expose] public section

namespace Erdos762

set_option linter.style.formal_proof_palomar false in
/--
The cochromatic number of $G$, denoted by $\zeta(G)$, is the minimum number of colours needed to
colour the vertices of $G$ such that each colour class induces either a complete graph or empty
graph.

Is it true that if $G$ has no $K_5$ and $\zeta(G)\geq 4$ then $\chi(G) \leq \zeta(G)+2$?

This has been disproved by Steiner [St24b], who constructed a graph $G$ with $\omega(G)=4$,
$\zeta(G)=4$, and $\chi(G)=7$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos762.lean"]
theorem erdos_762 :
    ¬ ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree 5 → 4 ≤ G.cochromaticNumber →
        G.chromaticNumber ≤ G.cochromaticNumber + 2 := by
  sorry

/--
A conjecture of Erdős, Gimbel, and Straight [EGS90], who proved that for every $n>2$ there exists
some $f(n)$ such that if $G$ contains no clique on $n$ vertices then $\chi(G)\leq \zeta(G)+f(n)$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000052"]
theorem erdos_762.variants.bounded_clique_number (n : ℕ) (hn : 2 < n) :
    ∃ f : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree n → G.chromaticNumber ≤ G.cochromaticNumber + f := by
  sorry

/--
This has been disproved by Steiner [St24b], who constructed a graph $G$ with $\omega(G)=4$,
$\zeta(G)=4$, and $\chi(G)=7$.
-/
@[category research solved, AMS 5]
theorem erdos_762.variants.steiner :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.cliqueNum = 4 ∧ G.cochromaticNumber = 4 ∧ G.chromaticNumber = 7 := by
  let adjB : Fin 13 → Fin 13 → Bool := fun u v =>
    let d := (u - v).val; d != 0 && d != 1 && d != 5 && d != 8 && d != 12
  let adj : Fin 13 → Fin 13 → Prop := fun u v => adjB u v = true
  let G : SimpleGraph (Fin 13) :=
    { Adj := adj
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  have hshift : ∀ a u v : Fin 13, G.Adj (u - a) (v - a) ↔ G.Adj u v := fun a u v => by
    simp [G, adj, adjB, sub_sub_sub_cancel_right]
  have hnot3 : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c →
      G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
    have h0 : ∀ b c : Fin 13, 0 ≠ b → 0 ≠ c → b ≠ c →
        G.Adj 0 b ∨ G.Adj 0 c ∨ G.Adj b c := by decide
    intro a b c hab hac hbc
    have := h0 (b - a) (c - a) (sub_ne_zero.mpr hab.symm).symm
      (sub_ne_zero.mpr hac.symm).symm (fun h => hbc (sub_left_inj.mp h))
    simpa only [← sub_self a, hshift] using this
  have hindep_le : ∀ s : Finset (Fin 13), G.IsIndepSet (s : Set (Fin 13)) → s.card ≤ 2 := by
    intro s hs; by_contra hgt; push Not at hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
    rcases hnot3 a b c hab hac hbc with h | h | h
    · exact hs ha hb hab h
    · exact hs ha hc hac h
    · exact hs hb hc hbc h
  have hcf5 : G.CliqueFree 5 := by
    let nbr : Fin 8 → Fin 13 := ![2, 3, 4, 6, 7, 9, 10, 11]
    have hnbr_inj : Function.Injective nbr := by decide
    have hN : ∀ v : Fin 13, G.Adj 0 v → ∃ i : Fin 8, nbr i = v := by decide
    have hno4 : ∀ a b c d : Fin 8, a < b → b < c → c < d →
        ¬ (adj (nbr a) (nbr b) ∧ adj (nbr a) (nbr c) ∧ adj (nbr a) (nbr d) ∧
           adj (nbr b) (nbr c) ∧ adj (nbr b) (nbr d) ∧ adj (nbr c) (nbr d)) := by decide
    intro s ⟨hs, hscard⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let t : Finset (Fin 13) := (s.erase a).image (· - a)
    let t' : Finset (Fin 8) := Finset.univ.filter fun i => nbr i ∈ t
    have ht_img : t'.image nbr = t := by
      ext x; simp only [Finset.mem_image, t', Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hx => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hadj : G.Adj 0 (b - a) := by
        have := (hshift a a b).mpr (hs ha (Finset.mem_of_mem_erase hb) hba.symm)
        rwa [sub_self] at this
      obtain ⟨i, hi⟩ := hN _ hadj
      exact ⟨i, hi.symm ▸ hx, hi⟩
    have ht'_card : t'.card = 4 := by
      have h1 : t.card = 4 := by
        rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem ha]
        omega
      rw [← Finset.card_image_of_injective t' hnbr_inj, ht_img, h1]
    let e := t'.orderEmbOfFin ht'_card
    have he_adj : ∀ p q : Fin 4, p < q → G.Adj (nbr (e p)) (nbr (e q)) := by
      intro p q hpq
      have hp : nbr (e p) ∈ t := (Finset.mem_filter.mp (t'.orderEmbOfFin_mem ht'_card p)).2
      have hq : nbr (e q) ∈ t := (Finset.mem_filter.mp (t'.orderEmbOfFin_mem ht'_card q)).2
      obtain ⟨u, hu, hpu⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, hqv⟩ := Finset.mem_image.mp hq
      have hne : u ≠ v := fun huv => by
        have : e p = e q := hnbr_inj (hpu.symm.trans (by rw [huv]; exact hqv))
        exact hpq.ne (e.injective this)
      rw [← hpu, ← hqv]
      exact (hshift a u v).mpr (hs (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) hne)
    exact hno4 (e 0) (e 1) (e 2) (e 3) (e.strictMono (by decide)) (e.strictMono (by decide))
      (e.strictMono (by decide))
      ⟨he_adj 0 1 (by decide), he_adj 0 2 (by decide), he_adj 0 3 (by decide),
       he_adj 1 2 (by decide), he_adj 1 3 (by decide), he_adj 2 3 (by decide)⟩
  have hcl4 : G.IsNClique 4 {0, 2, 4, 6} := by
    refine ⟨?_, by decide⟩
    intro u hu v hv huv
    revert u v; decide
  have hclique_le : ∀ s : Finset (Fin 13), G.IsClique (s : Set (Fin 13)) → s.card ≤ 4 := by
    intro s hs; by_contra hgt; push Not at hgt
    obtain ⟨t, hts, ht5⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ s.card)
    exact hcf5 t ⟨hs.subset hts, ht5⟩
  refine ⟨13, G, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · exact csSup_le ⟨4, {0, 2, 4, 6}, hcl4⟩ fun k ⟨s, hs⟩ => hs.2 ▸ hclique_le s hs.1
    · exact le_csSup ⟨4, fun k ⟨s, hs⟩ => hs.2 ▸ hclique_le s hs.1⟩ ⟨{0, 2, 4, 6}, hcl4⟩
  · refine le_antisymm ?_ ?_
    · refine iInf₂_le 4 ?_
      let c : Fin 13 → Fin 4 := ![0, 1, 0, 1, 0, 2, 0, 1, 3, 2, 3, 2, 3]
      have hc : ∀ u v : Fin 13, c u = c v → u ≠ v → G.Adj u v := by decide
      refine ⟨c, fun i => Or.inr ?_⟩
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
      exact ⟨fun h => G.ne_of_adj h, fun hne => hc u v (hu.trans hv.symm) hne⟩
    · refine le_iInf₂ fun k hk => ?_
      obtain ⟨c, hc⟩ := hk
      have hcard : 13 ≤ 4 * k := by
        calc 13 = (Finset.univ : Finset (Fin 13)).card := by simp
          _ = ∑ i : Fin k, (Finset.univ.filter fun v : Fin 13 => c v = i).card := by
              rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_filter.mpr
                fun _ _ h1 h2 => hij (h1.symm.trans h2))]
              congr 1; ext v; simp
          _ ≤ ∑ _i : Fin k, 4 := Finset.sum_le_sum fun i _ => by
              rcases hc i with hbot | htop
              · refine (hindep_le _ ?_).trans (by omega)
                intro u hu v hv _ hadj
                have h := congrArg (fun H : SimpleGraph _ => H.Adj ⟨u, (Finset.mem_filter.mp hu).2⟩
                  ⟨v, (Finset.mem_filter.mp hv).2⟩) hbot
                simp only [SimpleGraph.comap_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false] at h
                exact h hadj
              · refine hclique_le _ ?_
                intro u hu v hv huv
                have h := congrArg (fun H : SimpleGraph _ => H.Adj ⟨u, (Finset.mem_filter.mp hu).2⟩
                  ⟨v, (Finset.mem_filter.mp hv).2⟩) htop
                simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq,
                  Subtype.mk.injEq, eq_iff_iff] at h
                exact h.mpr huv
          _ = 4 * k := by simp [mul_comm]
      exact_mod_cast (by omega : 4 ≤ k)
  · refine le_antisymm ?_ ?_
    · refine SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨?_⟩
      let c : Fin 13 → Fin 7 := ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6]
      exact SimpleGraph.Coloring.mk c (by decide)
    · refine le_iInf fun k => le_iInf fun ⟨c⟩ => ?_
      have hcard : 13 ≤ 2 * k := by
        calc 13 = (Finset.univ : Finset (Fin 13)).card := by simp
          _ = ∑ i : Fin k, (Finset.univ.filter fun v : Fin 13 => c v = i).card := by
              rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_filter.mpr
                fun _ _ h1 h2 => hij (h1.symm.trans h2))]
              congr 1; ext v; simp
          _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun i _ => hindep_le _ fun u hu v hv _ hadj =>
              c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
          _ = 2 * k := by simp [mul_comm]
      exact_mod_cast (by omega : 7 ≤ k)

end Erdos762
