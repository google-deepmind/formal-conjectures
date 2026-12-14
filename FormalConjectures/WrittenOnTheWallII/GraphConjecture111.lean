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
# Written on the Wall II - Conjecture 111

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) listed this conjecture as open with an unreviewed
submitted proof. It is proved below using the local neighbourhood independence sum lemma and a
double-counting lower bound on minimum-degree vertices.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture111

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/--
WOWII [Conjecture 111](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$,
$$\alpha(G) \le \left\lceil 1 + |\overline{N}(S)| \cdot (l_{\mathrm{avg}}(G) - 1) \right\rceil,$$
where $\alpha(G)$ is the independence number, $S$ is the set of vertices of maximum degree
in the complement $\overline{G}$, $\overline{N}(S)$ is the set of vertices adjacent in
$\overline{G}$ to a vertex of $S$, and $l_{\mathrm{avg}}(G)$ is the average over $v$ of the
independence number of the subgraph of $G$ induced by the neighbourhood of $v$.
-/
@[category research solved, AMS 5]
theorem conjecture111 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
    let NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
    (G.indepNum : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ := by
  intro S NS
  by_cases hn1 : Fintype.card α ≤ 1
  · have ha_le_n : G.indepNum ≤ Fintype.card α := csSup_le
      ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩ fun _ ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ
    have hNS0 : NS.card = 0 := Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr
      fun w hw => let ⟨v, _, hvw, _⟩ := (Finset.mem_filter.mp hw).2
        hvw (Fintype.card_le_one_iff.mp hn1 v w)
    rw [hNS0]; norm_num; omega
  have hn : 1 < Fintype.card α := by omega
  let sig : ℕ := ∑ v : α, (indepNeighborsCard G v - 1)
  have hl_eq : l G - 1 = (sig : ℝ) / (Fintype.card α : ℝ) :=
    averageIndepNeighbors_sub_one_eq G h hn
  by_cases ha1 : G.indepNum ≤ 1
  · have hge0 : (0 : ℝ) ≤ (NS.card : ℝ) * (l G - 1) := by rw [hl_eq]; positivity
    exact le_trans (b := (1 : ℤ)) (by omega) (Int.le_ceil_iff.mpr (by push_cast; linarith))
  have hNS_pos : 1 ≤ NS.card := one_le_card_compl_neighbor_of_two_le_indepNum G (by omega)
  have hA : G.indepNum - 1 ≤ sig := indepNum_sub_one_le_sum_indepNeighborsCard_sub_one G h hn
  have hB : (G.indepNum : ℤ) * (((Fintype.card α - NS.card : ℕ) : ℤ) + 1) -
      (Fintype.card α : ℤ) - 1 ≤ (sig : ℤ) := by
    simpa only [sig, Nat.cast_sum] using
      indepNum_mul_non_compl_adj_le_sum_indepNeighborsCard_sub_one G
  have hNS_le : NS.card ≤ Fintype.card α := NS.card_le_univ
  have hkey_z : (Fintype.card α : ℤ) * ((G.indepNum : ℤ) - 2) < (NS.card : ℤ) * (sig : ℤ) := by
    set a : ℤ := (G.indepNum : ℤ); set n : ℤ := (Fintype.card α : ℤ)
    set t : ℤ := ((Fintype.card α - NS.card : ℕ) : ℤ)
    obtain ⟨ha2, hn2, ht0, hnt, ht_eq⟩ :
        2 ≤ a ∧ 2 ≤ n ∧ 0 ≤ t ∧ 1 ≤ n - t ∧ (NS.card : ℤ) = n - t := by omega
    rw [ht_eq]
    by_cases hle : a * t ≤ n
    · have hsig : a - 1 ≤ (sig : ℤ) := by omega
      have hmul : (n - t) * (a - 1) ≤ (n - t) * (sig : ℤ) := by nlinarith
      by_cases ht : t = 0 <;> nlinarith
    · set x : ℤ := a * t - n; set y : ℤ := n - t
      have hx1 : 1 ≤ x := by omega
      have hay : 1 ≤ a * y - a + 1 := by nlinarith
      have hid : a * (y * (x + a - 1) - n * (a - 2)) = x * (a * y - a + 1) + n := by
        simp only [x, y]; ring
      have hsig : x + a - 1 ≤ (sig : ℤ) := by simp only [x]; linarith
      have hmul : y * (x + a - 1) ≤ y * (sig : ℤ) := by nlinarith
      nlinarith
  have hkey_r : ((Fintype.card α : ℝ) * ((G.indepNum : ℝ) - 2)) < (NS.card : ℝ) * (sig : ℝ) := by
    exact_mod_cast hkey_z
  have hnpos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  refine Int.le_ceil_iff.mpr ?_
  rw [hl_eq, ← mul_div_assoc]
  have hdiv := (lt_div_iff₀ hnpos).mpr (by linarith : ((G.indepNum : ℝ) - 2) *
    (Fintype.card α : ℝ) < (NS.card : ℝ) * (sig : ℝ))
  push_cast; linarith

end WrittenOnTheWallII.GraphConjecture111
