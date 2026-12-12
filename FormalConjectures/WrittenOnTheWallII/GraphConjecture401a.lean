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
# Written on the Wall II - Conjecture 401a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Zixuan He refuted it in a
preprint: [doi:10.5281/zenodo.24665964](https://doi.org/10.5281/zenodo.24665964).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture401a

open SimpleGraph

private def adj401a (u v : Fin 19) : Bool :=
  u != v && (
    (u.1 < 6 && v.1 < 6) ||
    (u.1 < 6 && 6 ≤ v.1 && v.1 < 11 && u.1 + 5 ≤ v.1) ||
    (v.1 < 6 && 6 ≤ u.1 && u.1 < 11 && v.1 + 5 ≤ u.1) ||
    (u.1 == 0 && 11 ≤ v.1) ||
    (v.1 == 0 && 11 ≤ u.1))

private def deg401a (v : Fin 19) : ℕ :=
  if v.1 = 0 then 18
  else if v.1 < 6 then 11 - v.1
  else if v.1 < 11 then v.1 - 4
  else 1

private def counterexampleGraph : SimpleGraph (Fin 19) where
  Adj u v := adj401a u v = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

private instance : DecidableRel counterexampleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (adj401a u v = true))

/--
WOWII [Conjecture 401a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le 1 + \left\lfloor \frac{T}{\mathrm{disp}_{\mathrm{avg}}} \right\rfloor,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $T = \max_v \mathrm{Tdist}(v)$ where
$\mathrm{Tdist}(v)$ is the sum of the distances from $v$ to all vertices, and
$\mathrm{disp}_{\mathrm{avg}}$ is the average over $v$ of the number of distinct degrees among
the neighbours of $v$.

The claim is false: Zixuan He gave a counterexample on 19 vertices. It is a clique
$h_1, \dots, h_6$, vertices $a_j$ adjacent to $h_1, \dots, h_j$ for $2 \le j \le 6$, and eight
leaves adjacent to $h_1$. Here $\gamma_2 = 10$, $T = 35$ and $\mathrm{disp}_{\mathrm{avg}} = 74/19$,
so the right side is $9$.
-/
@[category research solved, AMS 5]
theorem conjecture401a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Tmax := Finset.univ.sup fun v => ∑ w, G.dist v w
      let disp : α → ℕ := fun v => ((G.neighborFinset v).image fun w => G.degree w).card
      (G.kDominationNumber 2 : ℤ) ≤
        1 + ⌊(Tmax : ℝ) / ((∑ v, disp v : ℕ) / (Fintype.card α : ℝ))⌋ := by
  intro h
  let G := counterexampleGraph
  have h0 : ∀ v : Fin 19, v ≠ 0 → G.Adj 0 v := by decide
  have hconn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases hu : u = 0
    · subst hu
      by_cases hv : v = 0
      · subst hv; exact Reachable.refl _
      · exact (h0 v hv).reachable
    · by_cases hv : v = 0
      · subst hv; exact (h0 u hu).symm.reachable
      · exact (h0 u hu).symm.reachable.trans (h0 v hv).reachable
  have hbound := h (Fin 19) G hconn (by decide)
  dsimp only at hbound
  have hdist2 : ∀ u w : Fin 19, G.dist u w ≤ 2 := by
    intro u w
    by_cases huw : u = w
    · subst huw; simp
    · by_cases hu : u = 0
      · subst hu; exact (G.dist_le (Walk.cons (h0 w (Ne.symm huw)) Walk.nil)).trans (by norm_num)
      · by_cases hw : w = 0
        · subst hw; exact (G.dist_le (Walk.cons (h0 u hu).symm Walk.nil)).trans (by norm_num)
        · exact G.dist_le (Walk.cons (h0 u hu).symm (Walk.cons (h0 w hw) Walk.nil))
  set T := Finset.univ.sup fun v => ∑ w, G.dist v w
  have hTmax : T ≤ 35 := by
    refine Finset.sup_le fun v _ => ?_
    let u : Fin 19 := if v = 0 then 1 else 0
    have huv : u ≠ v := by
      dsimp only [u]; split_ifs with hv
      · subst hv; decide
      · exact Ne.symm hv
    have hadj : G.Adj v u := by
      dsimp only [u]; split_ifs with hv
      · subst hv; exact h0 1 (by decide)
      · exact (h0 v hv).symm
    have hle : ∑ w : Fin 19, G.dist v w ≤
        ∑ w : Fin 19, (if w = v then 0 else if w = u then 1 else 2) := by
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with h1 h2
      · subst h1; simp
      · subst h2; exact G.dist_le (Walk.cons hadj Walk.nil)
      · exact hdist2 v w
    have hsum : (∑ w : Fin 19, if w = v then 0 else if w = u then 1 else 2) = 35 := by
      have : ∀ a b : Fin 19, b ≠ a →
          (∑ w : Fin 19, if w = a then 0 else if w = b then 1 else 2) = 35 := by
        intro a b hab
        simp [Finset.sum_ite, Finset.filter_ne', Finset.filter_eq',
          Finset.card_erase_of_mem, hab]
      exact this v u huv
    omega
  have htoFinset : ∀ p : Fin 19 → Bool,
      Finset.univ.filter (fun z => p z = true) = ((List.finRange 19).filter p).toFinset := by
    intro p; ext z; simp
  have hdeg_eq : ∀ v : Fin 19, G.degree v = deg401a v := by
    have hdeg_list :
        ∀ v : Fin 19, ((List.finRange 19).filter (adj401a v)).length = deg401a v := by
      decide
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
      ← hdeg_list v]
    have hfilt : Finset.univ.filter (G.Adj v) =
        ((List.finRange 19).filter (adj401a v)).toFinset :=
      htoFinset (adj401a v)
    rw [show (G.neighborSet v).toFinset = Finset.univ.filter (G.Adj v) by ext w; simp,
      hfilt, List.toFinset_card_of_nodup ((List.nodup_finRange 19).filter _)]
  have hdisp :
      (∑ v : Fin 19, ((G.neighborFinset v).image fun w => G.degree w).card) = 74 := by
    have hrew : ∀ v : Fin 19, ((G.neighborFinset v).image fun w => G.degree w).card =
        (((List.finRange 19).filter (adj401a v)).map deg401a).dedup.length := by
      intro v
      have himg : (G.neighborFinset v).image (fun w => G.degree w) =
          (((List.finRange 19).filter (adj401a v)).map deg401a).toFinset := by
        ext d
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
          List.mem_map, List.mem_filter, List.mem_finRange, true_and, hdeg_eq]
        rfl
      rw [himg, List.card_toFinset]
    simp_rw [hrew, Fin.sum_univ_def]
    decide
  have hkdom : 10 ≤ G.kDominationNumber 2 := by
    refine le_csInf ⟨19, Finset.univ, by simp [IsKDominating], by decide⟩ ?_
    rintro n ⟨D, hD, rfl⟩
    let L : Finset (Fin 19) := Finset.univ.filter (fun v => 11 ≤ v.1)
    have hLcard : L.card = 8 := by decide
    have hleaf : ∀ v : Fin 19, 11 ≤ v.1 → (Finset.univ.filter (G.Adj v)).card = 1 := by
      intro v hv
      rw [show Finset.univ.filter (G.Adj v) = G.neighborFinset v by ext w; simp,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg_eq v]
      simp only [deg401a]; split_ifs <;> omega
    have hLD : L ⊆ D := by
      intro v hv
      by_contra hvD
      have h2 := hD v hvD
      have h1 : (D.filter (G.Adj v)).card ≤ (Finset.univ.filter (G.Adj v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hdeg1 := hleaf v (Finset.mem_filter.mp hv).2
      omega
    by_contra hlt
    have hsdiff : (D \ L).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hLD, hLcard]; omega
    let M : Finset (Fin 19) := Finset.univ.filter (fun v => 1 ≤ v.1 ∧ v.1 < 11)
    have hMcard : M.card = 10 := by decide
    have hnot_sub : ¬ M ⊆ D \ L := fun hsub => by
      have := Finset.card_le_card hsub; omega
    obtain ⟨v, hvM, hvDL⟩ := Finset.not_subset.mp hnot_sub
    have hvM' := (Finset.mem_filter.mp hvM).2
    have hvL : v ∉ L := by simp [L]; omega
    have hvD : v ∉ D := fun h => hvDL (Finset.mem_sdiff.mpr ⟨h, hvL⟩)
    have hML : ∀ u w : Fin 19, 1 ≤ u.1 → u.1 < 11 → 11 ≤ w.1 → ¬ G.Adj u w := by decide
    have hsub : D.filter (G.Adj v) ⊆ D \ L := by
      intro w hw
      obtain ⟨hwD, hvw⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_sdiff.mpr
        ⟨hwD, fun hwL => hML v w hvM'.1 hvM'.2 (Finset.mem_filter.mp hwL).2 hvw⟩
    have h2 := hD v hvD
    have hle := Finset.card_le_card hsub
    omega
  rw [hdisp] at hbound
  have hcard : Fintype.card (Fin 19) = 19 := Fintype.card_fin 19
  rw [hcard] at hbound
  push_cast at hbound
  have hkdomZ : (10 : ℤ) ≤ (G.kDominationNumber 2 : ℤ) := by exact_mod_cast hkdom
  have hfloor : (9 : ℤ) ≤ ⌊(T : ℝ) / (74 / 19 : ℝ)⌋ := by omega
  have hreal : (9 : ℝ) ≤ (T : ℝ) / (74 / 19 : ℝ) := by
    exact_mod_cast Int.le_floor.mp hfloor
  have hTreal : (T : ℝ) ≤ 35 := by exact_mod_cast hTmax
  linarith

end WrittenOnTheWallII.GraphConjecture401a
