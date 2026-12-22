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
# Mader's conjecture on connectivity-keeping trees in $k$-connected graphs (2010)

In 2010, Wolfgang Mader conjectured [Ma10] that for every positive integer $k$ and every finite
tree $T$ of order $m$, every finite $k$-connected graph $G$ with minimum degree
$\delta(G) \ge \lfloor 3k / 2 \rfloor + m - 1$ contains a subtree $T' \cong T$ such that
$G - V(T')$ is still $k$-connected.

The minimum-degree bound $\lfloor 3k / 2 \rfloor + m - 1$ is best possible (for instance, at
$k = 2, m = 1$, the $4$-cycle $C_4$ is $2$-connected with $\delta(C_4) = 2$, yet deleting any
single vertex leaves a path $P_3$ which is not $2$-connected). The case $m = 1$ is a classical
theorem of Chartrand, Kaugars, and Lick [CKL72], the case $k = 1$ (preserving connectedness) was
proved by Diwan and Tholiya [DT09], and Mader proved the conjecture for paths [Ma10] and for
$k = 2$ [Ma12]; the general conjecture for $k \ge 3$ remains open (see also [Ha25]).

*References:*
* [CKL72] Chartrand, G., Kaugars, A. and Lick, D. R. (1972). "Critically $n$-connected graphs."
  *Proc. Amer. Math. Soc.* 32, pp. 63--68.
* [DT09] Diwan, A. A. and Tholiya, N. P. (2009). "Non-separating trees in connected graphs."
  *Discrete Math.* 309, pp. 5235--5237.
* [Ma10] Mader, W. (2010). "Connectivity keeping paths in $k$-connected graphs."
  *J. Graph Theory* 65, pp. 61--69.
* [Ma12] Mader, W. (2012). "Connectivity keeping trees in $k$-connected graphs."
  *J. Graph Theory* 69, pp. 324--329.
* [Ha25] Hasunuma, T. (2025). "Mader's conjecture and its variants for cographs."
  [arXiv:2511.12499](https://arxiv.org/abs/2511.12499)
-/

@[expose] public section

open SimpleGraph

namespace MaderConjecture

/--
**Mader's conjecture (2010).**
For every integer $k \ge 2$ and every finite tree $T$ on $W$, every finite $k$-connected graph $G$
with minimum degree $\delta(G) \ge \lfloor 3k / 2 \rfloor + |W| - 1$ contains an isomorphic
subgraph $T' \cong T$ (given by an injective graph homomorphism `f : T →g G`) such that the
induced subgraph `G.induce (Set.range f)ᶜ` obtained by deleting $V(T')$ is still $k$-connected.

Note: we restrict to $2 \le k$ because `SimpleGraph.IsKConnected G k` requires $k < |V(G)|$; at
$k = 1$, $m = 1$, $G = K_2$ has $\delta(K_2) = 1 = \lfloor 3/2 \rfloor + 1 - 1$, and deleting one
vertex leaves $K_1$, which is connected but has $|V(K_1)| = 1 \not> 1$. For $k \ge 2$,
$\lfloor 3k/2 \rfloor \ge k + 1 > k$ automatically ensures $|V(G - V(T'))| > k$.
-/
@[category research open, AMS 5]
theorem mader_conjecture :
    ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph W) (k : ℕ),
      2 ≤ k →
      T.IsTree →
      G.IsKConnected k →
      3 * k / 2 + Fintype.card W - 1 ≤ G.minDegree →
      ∃ f : T →g G, Function.Injective f ∧ (G.induce (Set.range f)ᶜ).IsKConnected k := by
  sorry

/-- A complete graph `⊤ : SimpleGraph V` is `k`-connected if and only if `k < Fintype.card V`. -/
@[category API, AMS 5]
theorem isKConnected_top_iff {V : Type*} [Fintype V] (k : ℕ) :
    (⊤ : SimpleGraph V).IsKConnected k ↔ k < Fintype.card V := by
  constructor
  · exact fun h => h.1
  · intro hk
    refine ⟨hk, fun S hS => ?_⟩
    have hcard : S.card < Fintype.card V := lt_trans hS hk
    have hne : Nonempty ↑((S : Set V)ᶜ) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hsub : (Finset.univ : Finset V) ⊆ S := fun v _ => by
        by_contra hv
        exact h.false ⟨v, hv⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable (show (⊤ : SimpleGraph V).Adj u.1 v.1 from Subtype.coe_ne_coe.mpr huv)

/-- Sanity check: Mader's conjecture holds for every complete graph `G = ⊤`. -/
@[category test, AMS 5]
theorem mader_conjecture_complete {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (T : SimpleGraph W) (k : ℕ) (hk : 2 ≤ k)
    (hT : T.IsTree)
    (hdeg : 3 * k / 2 + Fintype.card W - 1 ≤ (⊤ : SimpleGraph V).minDegree) :
    ∃ f : T →g (⊤ : SimpleGraph V),
      Function.Injective f ∧ ((⊤ : SimpleGraph V).induce (Set.range f)ᶜ).IsKConnected k := by
  classical
  have hWne : Nonempty W := hT.1.nonempty
  have hWpos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hVne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hmin0 : (⊤ : SimpleGraph V).minDegree = 0 := by
      simp [SimpleGraph.minDegree]
    omega
  have hmin_lt : (⊤ : SimpleGraph V).minDegree < Fintype.card V := by
    obtain ⟨v₀⟩ := hVne
    exact lt_of_le_of_lt (SimpleGraph.minDegree_le_degree _ v₀)
      (SimpleGraph.degree_lt_card_verts v₀)
  have hcardV : 3 * k / 2 + Fintype.card W ≤ Fintype.card V := by omega
  have hWleV : Fintype.card W ≤ Fintype.card V := by omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hWleV
  let f : T →g (⊤ : SimpleGraph V) :=
    ⟨e, fun {u v} huv => e.injective.ne (T.ne_of_adj huv)⟩
  refine ⟨f, e.injective, ?_⟩
  have hcard_compl : Fintype.card ↑((Set.range f)ᶜ) = Fintype.card V - Fintype.card W := by
    have hf_inj : Function.Injective f := e.injective
    rw [Fintype.card_compl_set, Set.card_range_of_injective hf_inj]
  have hk_lt : k < Fintype.card ↑((Set.range f)ᶜ) := by omega
  have hind : (⊤ : SimpleGraph V).induce (Set.range f)ᶜ = ⊤ := by
    ext u v; simp
  rw [hind, isKConnected_top_iff]
  exact hk_lt

/-- Sharpness sanity check at $k = 2, m = 1$: the $4$-cycle $C_4$ on `Fin 4` is $2$-connected with
minimum degree $2 = \lfloor 3 \cdot 2 / 2 \rfloor + 1 - 2$, yet deleting any single vertex leaves
a graph that is not $2$-connected. -/
@[category test, AMS 5]
theorem c4_sharp_k2_m1 :
    let C4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun i j : Fin 4 =>
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0))
    C4.IsKConnected 2 ∧ C4.minDegree = 2 ∧
      ∀ v : Fin 4, ¬ (C4.induce ({v} : Set (Fin 4))ᶜ).IsKConnected 2 := by
  intro C4
  have hAdj : ∀ a b : Fin 4, C4.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [C4, SimpleGraph.fromRel_adj]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by decide, fun S hS => ?_⟩
    have hS_le : S.card ≤ 1 := by omega
    have hcard_compl : 3 ≤ Fintype.card ↑((S : Set (Fin 4))ᶜ) := by
      rw [Fintype.card_compl_set, Fintype.card_fin]
      have hScard : Fintype.card ↑(S : Set (Fin 4)) = S.card := Fintype.card_coe S
      omega
    have hne : Nonempty ↑((S : Set (Fin 4))ᶜ) := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · by_cases hadj : C4.Adj u.1 v.1
      · exact Adj.reachable hadj
      · have hcomm : ∃ w : Fin 4, w ∉ S ∧ C4.Adj u.1 w ∧ C4.Adj w v.1 := by
          rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
          have huv' : u ≠ v := fun h => huv (Subtype.ext h)
          have hpair : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
            fin_cases u <;> fin_cases v <;> simp_all
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases h1 : (1 : Fin 4) ∈ S
            · refine ⟨3, fun h3 => ?_, by simp [hAdj], by simp [hAdj]⟩
              have hsub : ({1, 3} : Finset (Fin 4)) ⊆ S := by
                intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
              have := Finset.card_le_card hsub; simp at this; omega
            · exact ⟨1, h1, by simp [hAdj], by simp [hAdj]⟩
          · by_cases h1 : (1 : Fin 4) ∈ S
            · refine ⟨3, fun h3 => ?_, by simp [hAdj], by simp [hAdj]⟩
              have hsub : ({1, 3} : Finset (Fin 4)) ⊆ S := by
                intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
              have := Finset.card_le_card hsub; simp at this; omega
            · exact ⟨1, h1, by simp [hAdj], by simp [hAdj]⟩
          · by_cases h0 : (0 : Fin 4) ∈ S
            · refine ⟨2, fun h2 => ?_, by simp [hAdj], by simp [hAdj]⟩
              have hsub : ({0, 2} : Finset (Fin 4)) ⊆ S := by
                intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
              have := Finset.card_le_card hsub; simp at this; omega
            · exact ⟨0, h0, by simp [hAdj], by simp [hAdj]⟩
          · by_cases h0 : (0 : Fin 4) ∈ S
            · refine ⟨2, fun h2 => ?_, by simp [hAdj], by simp [hAdj]⟩
              have hsub : ({0, 2} : Finset (Fin 4)) ⊆ S := by
                intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
              have := Finset.card_le_card hsub; simp at this; omega
            · exact ⟨0, h0, by simp [hAdj], by simp [hAdj]⟩
        obtain ⟨w, hwS, huw, hwv⟩ := hcomm
        exact (Adj.reachable (show (C4.induce ((S : Set (Fin 4))ᶜ)).Adj u ⟨w, hwS⟩ from huw)).trans
          (Adj.reachable (show (C4.induce ((S : Set (Fin 4))ᶜ)).Adj ⟨w, hwS⟩ v from hwv))
  · have hdeg : ∀ v : Fin 4, C4.degree v = 2 := by
      intro v; fin_cases v <;> decide
    apply le_antisymm
    · calc C4.minDegree ≤ C4.degree 0 := SimpleGraph.minDegree_le_degree _ _
        _ = 2 := hdeg 0
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_minimal_degree_vertex C4
      rw [hv, hdeg v]
  · intro v h2
    let opp : Fin 4 := v + 2
    have hopp_ne : opp ≠ v := by fin_cases v <;> decide
    let oppSub : ↑(({v} : Set (Fin 4))ᶜ) := ⟨opp, by simp [hopp_ne]⟩
    have hconn := h2.2 {oppSub} (by simp)
    let U : Set ↑(({v} : Set (Fin 4))ᶜ) := (({oppSub} : Finset ↑(({v} : Set (Fin 4))ᶜ)) : Set _)ᶜ
    let a : Fin 4 := v + 1
    let b : Fin 4 := v + 3
    have ha_ne_v : a ≠ v := by fin_cases v <;> decide
    have hb_ne_v : b ≠ v := by fin_cases v <;> decide
    have ha_ne_opp : a ≠ opp := by fin_cases v <;> decide
    have hb_ne_opp : b ≠ opp := by fin_cases v <;> decide
    let aSub : ↑U := ⟨⟨a, by simp [ha_ne_v]⟩, by simp [U, oppSub, ha_ne_opp]⟩
    let bSub : ↑U := ⟨⟨b, by simp [hb_ne_v]⟩, by simp [U, oppSub, hb_ne_opp]⟩
    obtain ⟨p⟩ := hconn aSub bSub
    have hno_adj : ∀ x y : ↑U, ¬ ((C4.induce ({v} : Set (Fin 4))ᶜ).induce U).Adj x y := by
      intro x y hxy
      rcases x with ⟨⟨x, hxv⟩, hxopp⟩
      rcases y with ⟨⟨y, hyv⟩, hyopp⟩
      simp only [U, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.coe_singleton,
        Subtype.ext_iff, oppSub] at hxv hyv hxopp hyopp
      have hxy' : C4.Adj x y := hxy
      fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all [opp]
    have hne_ab : aSub ≠ bSub := by
      intro h
      have : a = b := congrArg (fun z => z.1.1) h
      fin_cases v <;> simp [a, b] at this
    have hstep_ex : ∃ w, ((C4.induce ({v} : Set (Fin 4))ᶜ).induce U).Adj aSub w := by
      generalize hb : bSub = b' at p
      cases p with
      | nil => exact absurd hb.symm hne_ab
      | cons hstep _ => exact ⟨_, hstep⟩
    obtain ⟨w, hstep⟩ := hstep_ex
    exact hno_adj _ _ hstep

/-- Illustrating why `mader_conjecture` assumes $2 \le k$: at $k = 1, m = 1$, $K_2$ is
$1$-connected with $\delta(K_2) = 1 = \lfloor 3 \cdot 1 / 2 \rfloor + 1 - 1$, yet deleting any
vertex leaves $K_1$, which is connected but not `IsKConnected · 1` because $|V(K_1)| = 1 \le 1$. -/
@[category test, AMS 5]
theorem k2_not_isKConnected_one_after_vertex_deletion :
    (⊤ : SimpleGraph (Fin 2)).IsKConnected 1 ∧
    (⊤ : SimpleGraph (Fin 2)).minDegree = 1 ∧
    ∀ v : Fin 2, ¬ ((⊤ : SimpleGraph (Fin 2)).induce ({v} : Set (Fin 2))ᶜ).IsKConnected 1 := by
  refine ⟨(isKConnected_top_iff 1).mpr (by decide), ?_, fun v h => ?_⟩
  · apply le_antisymm
    · calc (⊤ : SimpleGraph (Fin 2)).minDegree ≤ (⊤ : SimpleGraph (Fin 2)).degree 0 :=
          SimpleGraph.minDegree_le_degree _ _
        _ = 1 := by decide
    · obtain ⟨v, hv⟩ := SimpleGraph.exists_minimal_degree_vertex (⊤ : SimpleGraph (Fin 2))
      rw [hv]; fin_cases v <;> decide
  · have hcard : Fintype.card ↑(({v} : Set (Fin 2))ᶜ) = 1 := by
      rw [Fintype.card_compl_set, Fintype.card_fin]
      simp
    exact absurd h.1 (by omega)

end MaderConjecture
