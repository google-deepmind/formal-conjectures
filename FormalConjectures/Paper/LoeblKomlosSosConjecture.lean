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
# The Loebl–Komlós–Sós conjecture (1995)

Let $k$ be a natural number. If at least half of the vertices of a nonempty finite simple
graph $G$ have degree at least $k$, then $G$ contains every tree with $k$ edges.

The case $k = \lfloor n/2 \rfloor$ is the $n/2$–$n/2$–$n/2$ conjecture of Loebl; see
`FormalConjectures.ErdosProblems.«580»`. The approximate form was proved by Hladký,
Komlós, Piguet, Simonovits, Stein, and Szemerédi. The exact conjecture remains open.

*References:*
* P. Erdős, Z. Füredi, M. Loebl, and V. T. Sós, *Discrepancy of trees*,
  Studia Sci. Math. Hungar. **30** (1995), 47–57.
* J. Hladký, J. Komlós, D. Piguet, M. Simonovits, M. Stein, and E. Szemerédi,
  *The Approximate Loebl–Komlós–Sós Conjecture IV: Embedding Techniques and the Proof of
  the Main Result*, SIAM J. Discrete Math. **31** (2017), 1072–1148.
  [doi:10.1137/140982878](https://doi.org/10.1137/140982878)
* [MathWorld](https://mathworld.wolfram.com/Loebl-Komlos-SosConjecture.html)
-/

@[expose] public section

open SimpleGraph

namespace LoeblKomlosSosConjecture

/-- At least half of the vertices of `G` have degree at least `k`. -/
def MedianDegreeAtLeast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  Fintype.card V ≤ 2 * (Finset.univ.filter fun v => k ≤ G.degree v).card

/--
**The Loebl–Komlós–Sós conjecture (1995).**

For every $k$, if at least half of the vertices of a nonempty finite simple graph $G$ have
degree at least $k$, then $G$ contains every tree on $k + 1$ vertices.
-/
@[category research open, AMS 5]
theorem loebl_komlos_sos_conjecture (k : ℕ) {V W : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : MedianDegreeAtLeast G k)
    (T : SimpleGraph W) (hT : T.IsTree) (hcard : Fintype.card W = k + 1) :
    T.IsContained G := by
  sorry

/-- The median-degree hypothesis forces a vertex of degree at least $k$. -/
@[category API, AMS 5]
lemma exists_degree_ge_of_medianDegreeAtLeast {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hG : MedianDegreeAtLeast G k) :
    ∃ v, k ≤ G.degree v := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hS : 0 < (Finset.univ.filter fun v => k ≤ G.degree v).card := by
    have : 0 < 2 * (Finset.univ.filter fun v => k ≤ G.degree v).card :=
      lt_of_lt_of_le hpos hG
    exact Nat.pos_of_mul_pos_left this
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hS
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- A graph on fewer vertices cannot contain a graph on more vertices. -/
@[category API, AMS 5]
lemma not_isContained_of_card_lt {V W : Type*} [Fintype V] [Fintype W]
    (T : SimpleGraph W) (G : SimpleGraph V) (hcard : Fintype.card V < Fintype.card W) :
    ¬ T.IsContained G := by
  rintro ⟨f⟩
  exact (Nat.not_le_of_lt hcard) (Fintype.card_le_of_injective f f.injective)

/-- For $k = 0$, every nonempty graph contains every tree on one vertex. -/
@[category test, AMS 5]
theorem loebl_komlos_sos_of_zero {V W : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : SimpleGraph W) (hT : T.IsTree) (hcard : Fintype.card W = 1) :
    T.IsContained G := by
  have hW : Nonempty W := hT.connected.nonempty
  have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨Hom.toCopy ⟨fun _ => v, ?_⟩ ?_⟩
  · intro a b hab
    exact (hab.ne (hsub.elim a b)).elim
  · intro a b _
    exact hsub.elim a b

/-- For $k = 1$, the median-degree hypothesis produces an edge, hence every tree on two
vertices. -/
@[category test, AMS 5]
theorem loebl_komlos_sos_of_one {V W : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : MedianDegreeAtLeast G 1)
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hcard : Fintype.card W = 2) :
    T.IsContained G := by
  obtain ⟨v, hv⟩ := exists_degree_ge_of_medianDegreeAtLeast G hG
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (Nat.succ_le_iff.mp hv)
  have hedgeT : T.edgeFinset.Nonempty := by
    have hcardE : T.edgeFinset.card + 1 = 2 := by
      simpa [hcard] using hT.card_edgeFinset
    exact Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hedgeT
  revert he
  refine Sym2.ind (fun a b he => ?_) e
  have hab : T.Adj a b := by
    simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
  have hne : a ≠ b := hab.ne
  have hW : ∀ x : W, x = a ∨ x = b := by
    have : Fintype.card W ≤ 2 := by omega
    intro x
    by_contra hx
    push Not at hx
    have hthree : 3 ≤ Fintype.card W := by
      have hsub : ({a, b, x} : Finset W).card = 3 := by
        simp [hne, hx.1.symm, hx.2.symm]
      exact hsub ▸ Finset.card_le_univ _
    omega
  let f : W → V := fun x => if x = a then v else w
  refine ⟨Hom.toCopy ⟨f, ?_⟩ ?_⟩
  · intro x y hxy
    have hx : x = a ∨ x = b := hW x
    have hy : y = a ∨ y = b := hW y
    have hxy' : x ≠ y := hxy.ne
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hxy' (hx.trans hy.symm)).elim
    · subst hx; subst hy
      simpa [f, hne.symm] using hw
    · subst hx; subst hy
      simpa [f, hne.symm] using hw.symm
    · exact (hxy' (hx.trans hy.symm)).elim
  · intro x y hxy
    have hx : x = a ∨ x = b := hW x
    have hy : y = a ∨ y = b := hW y
    have hvw : v ≠ w := hw.ne
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hx.trans hy.symm
    · exact (hvw (by simpa [f, hx, hy, hne.symm] using hxy)).elim
    · exact (hvw (by simpa [f, hx, hy, hne.symm] using hxy.symm)).elim
    · exact hx.trans hy.symm

/-- The star $K_{1,k}$ embeds in every graph satisfying the Loebl–Komlós–Sós hypothesis. -/
@[category test, AMS 5]
theorem star_isContained_of_medianDegreeAtLeast (k : ℕ) {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : MedianDegreeAtLeast G k) :
    (starGraph (0 : Fin (k + 1))).IsContained G := by
  obtain ⟨v, hv⟩ := exists_degree_ge_of_medianDegreeAtLeast G hG
  have hcard : k ≤ (G.neighborFinset v).card := by
    rwa [card_neighborFinset_eq_degree]
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ s := (s.equivFinOfCardEq hscard).symm
  let f : Fin (k + 1) → V := fun i =>
    if hi : i = 0 then v else e (Fin.pred i hi)
  have hmem : ∀ i (hi : i ≠ 0), (e (Fin.pred i hi) : V) ∈ G.neighborFinset v := fun i hi =>
    hs (e (Fin.pred i hi)).2
  refine ⟨Hom.toCopy ⟨f, ?_⟩ ?_⟩
  · intro i j hij
    have hij' : i ≠ j ∧ (i = 0 ∨ j = 0) := starGraph_adj.mp hij
    rcases hij'.2 with hi | hj
    · subst hi
      have hj0 : j ≠ 0 := hij'.1.symm
      simp [f, hj0]
      exact (G.mem_neighborFinset v _).1 (hmem j hj0)
    · subst hj
      have hi0 : i ≠ 0 := hij'.1
      simp [f, hi0]
      exact ((G.mem_neighborFinset v _).1 (hmem i hi0)).symm
  · intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · have hfi : f i = v := by simp [f, hi]
      have hfj : f j = e (Fin.pred j hj) := by simp [f, hj]
      have hne : (e (Fin.pred j hj) : V) ≠ v :=
        ((G.mem_neighborFinset v _).1 (hmem j hj)).ne'
      exact (hne (by simpa [hfi, hfj] using hij.symm)).elim
    · have hfj : f j = v := by simp [f, hj]
      have hfi : f i = e (Fin.pred i hi) := by simp [f, hi]
      have hne : (e (Fin.pred i hi) : V) ≠ v :=
        ((G.mem_neighborFinset v _).1 (hmem i hi)).ne'
      exact (hne (by simpa [hfi, hfj] using hij)).elim
    · have hfi : f i = e (Fin.pred i hi) := by simp [f, hi]
      have hfj : f j = e (Fin.pred j hj) := by simp [f, hj]
      have heq : e (Fin.pred i hi) = e (Fin.pred j hj) :=
        Subtype.ext (by simpa [hfi, hfj] using hij)
      exact Fin.pred_inj.mp (e.injective heq)

/-- Every vertex of the complete graph $K_k$ has degree $k - 1$. -/
@[category test, AMS 5]
theorem complete_fin_degree {k : ℕ} (v : Fin k) :
    (⊤ : SimpleGraph (Fin k)).degree v = k - 1 :=
  by simp [(IsRegularOfDegree.top (V := Fin k)).degree_eq v]

/-- The complete graph $K_k$ cannot contain a tree on $k + 1$ vertices. -/
@[category test, AMS 5]
theorem complete_fin_not_isContained_tree {k : ℕ} (_hk : 1 ≤ k) {W : Type*}
    [Fintype W] (T : SimpleGraph W) (_hT : T.IsTree) (hcard : Fintype.card W = k + 1) :
    ¬ T.IsContained (⊤ : SimpleGraph (Fin k)) :=
  not_isContained_of_card_lt T ⊤ (by simp [hcard])

end LoeblKomlosSosConjecture
