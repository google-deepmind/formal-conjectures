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
# Written on the Wall II - Conjecture 395a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The conjecture is false. We construct an explicit 33-vertex connected counterexample with
minimum degree 1 consisting of a central hub `0`, two disjoint copies of the 9-vertex gadget `C_9`
(obtained from $K_{3,3} - e$ by subdividing the missing edge twice through a vertex `z`, so
`C_9` has 6 vertices of degree 3, 2 vertices of degree 2, and `z` of degree 3 joined to `0`), and
14 pendant leaves attached to `0`. This graph has:
- `|M| = 14` (both degrees 1 and 3 occur 14 times; the smallest mode is 1),
- `|V \ A_δ| = 19`, hence `μ(G[V - A_δ]) ≤ ⌊19 / 2⌋ = 9`,
- `N(A_2) = {3, 6, 9, 12, 15, 18}` is an independent set, hence `μ(G[N(A_2)]) = 0`,
- every 2-dominating set must contain all 14 leaves and at least 5 vertices in each copy of `C_9`,
  giving `γ_2(G) ≥ 24 > 23 = 14 + 9 + 0`.

Replacing the 2 copies of `C_9` and 14 leaves by `m ≥ 2` copies of `C_9` and `7m` leaves on `0`
yields an infinite family of connected counterexamples on `16m + 1` vertices with unbounded
violation `γ_2(G_m) - (|M| + μ(G_m[V - A_δ]) + μ(G_m[N(A_2)])) = m - 1 → ∞`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture395a

open SimpleGraph

private def adjC9 (u v : ℕ) : Bool :=
  let a := min u v
  let b := max u v
  (a < 3 && 3 ≤ b && b < 6 && !(a == 2 && b == 5)) ||
  (a == 2 && b == 6) || (a == 6 && b == 8) ||
  (a == 5 && b == 7) || (a == 7 && b == 8)

private def adj395a (u v : Fin 33) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && (b == 9 || b == 18 || 19 ≤ b)) ||
  (1 ≤ a && b ≤ 9 && adjC9 (a - 1) (b - 1)) ||
  (10 ≤ a && b ≤ 18 && adjC9 (a - 10) (b - 10))

private def degVal (v : Fin 33) : ℕ :=
  if v.1 == 0 then 16
  else if v.1 == 7 || v.1 == 8 || v.1 == 16 || v.1 == 17 then 2
  else if 19 ≤ v.1 then 1
  else 3

private def freqVal (d : ℕ) : ℕ :=
  if d == 1 then 14
  else if d == 2 then 4
  else if d == 3 then 14
  else if d == 16 then 1
  else 0

private def nbrs395a (v : Fin 33) : Finset (Fin 33) :=
  match v.1 with
  | 0  => {9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32}
  | 1  => {4, 5, 6}
  | 2  => {4, 5, 6}
  | 3  => {4, 5, 7}
  | 4  => {1, 2, 3}
  | 5  => {1, 2, 3}
  | 6  => {1, 2, 8}
  | 7  => {3, 9}
  | 8  => {6, 9}
  | 9  => {0, 7, 8}
  | 10 => {13, 14, 15}
  | 11 => {13, 14, 15}
  | 12 => {13, 14, 16}
  | 13 => {10, 11, 12}
  | 14 => {10, 11, 12}
  | 15 => {10, 11, 17}
  | 16 => {12, 18}
  | 17 => {15, 18}
  | 18 => {0, 16, 17}
  | _  => {0}

private def G395a : SimpleGraph (Fin 33) where
  Adj u v := adj395a u v = true
  symm := ⟨fun _ _ h => by simpa [adj395a, min_comm, max_comm] using h⟩
  loopless := ⟨fun u hu => by
    simp only [adj395a, adjC9, min_self, max_self, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hu
    omega⟩

private instance : DecidableRel G395a.Adj := fun u v =>
  inferInstanceAs (Decidable (adj395a u v = true))

/--
WOWII [Conjecture 395a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le |M| + \mu(G[V - A_\delta]) + \mu(G[N(A_2)]),$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $M$ is the set of vertices whose degree is
the smallest mode of the degree sequence, $\mu(H)$ is the matching number of $H$, $A_\delta$ is the
set of vertices of minimum degree, $A_2$ is the set of vertices of degree 2, and $N(S)$ is the set
of vertices adjacent to a vertex of $S$.

This conjecture is false: `G395a` is a connected 33-vertex graph (40 edges, $\delta = 1$) with
$|M| = 14$, $\mu(G[V - A_\delta]) \le 9$, $\mu(G[N(A_2)]) = 0$, and $\gamma_2(G) \ge 24 > 23$.
-/
@[category research solved, AMS 5]
theorem conjecture395a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
      let M := Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v) ∧
        (f (G.degree u) = f (G.degree v) → G.degree v ≤ G.degree u)
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let A2 := Finset.univ.filter fun v => G.degree v = 2
      let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
      (G.kDominationNumber 2 : ℝ) ≤
        M.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
          (G.induce (↑(N A2) : Set α)).matchingNumber := by
  intro hall
  -- 0. Connectivity of G395a
  have hconn : G395a.Connected := by
    refine Connected.mk fun u v => ?_
    suffices h0 : ∀ w : Fin 33, G395a.Reachable 0 w from (h0 u).symm.trans (h0 v)
    have hstep : ∀ x y : Fin 33, G395a.Reachable 0 x → G395a.Adj x y → G395a.Reachable 0 y :=
      fun _ _ hx hxy => hx.trans hxy.reachable
    have r0 : G395a.Reachable 0 0 := Reachable.refl 0
    have r9 : G395a.Reachable 0 9 := hstep 0 9 r0 (by decide)
    have r18 : G395a.Reachable 0 18 := hstep 0 18 r0 (by decide)
    have r7 : G395a.Reachable 0 7 := hstep 9 7 r9 (by decide)
    have r8 : G395a.Reachable 0 8 := hstep 9 8 r9 (by decide)
    have r3 : G395a.Reachable 0 3 := hstep 7 3 r7 (by decide)
    have r6 : G395a.Reachable 0 6 := hstep 8 6 r8 (by decide)
    have r16 : G395a.Reachable 0 16 := hstep 18 16 r18 (by decide)
    have r17 : G395a.Reachable 0 17 := hstep 18 17 r18 (by decide)
    have r12 : G395a.Reachable 0 12 := hstep 16 12 r16 (by decide)
    have r15 : G395a.Reachable 0 15 := hstep 17 15 r17 (by decide)
    intro w
    fin_cases w
    · exact r0
    · exact hstep 6 1 r6 (by decide)
    · exact hstep 6 2 r6 (by decide)
    · exact r3
    · exact hstep 3 4 r3 (by decide)
    · exact hstep 3 5 r3 (by decide)
    · exact r6
    · exact r7
    · exact r8
    · exact r9
    · exact hstep 15 10 r15 (by decide)
    · exact hstep 15 11 r15 (by decide)
    · exact r12
    · exact hstep 12 13 r12 (by decide)
    · exact hstep 12 14 r12 (by decide)
    · exact r15
    · exact r16
    · exact r17
    · exact r18
    all_goals exact hstep 0 _ r0 (by decide)
  have hspec := hall (Fin 33) G395a hconn (by decide)
  extract_lets f M Ad A2 N at hspec
  -- Fast explicit neighborhood and degree tables
  have hnbr_mem : ∀ v u : Fin 33, G395a.Adj v u ↔ u ∈ nbrs395a v := by decide
  have hnbr : ∀ v : Fin 33, G395a.neighborFinset v = nbrs395a v := by
    intro v; ext u; rw [SimpleGraph.mem_neighborFinset, hnbr_mem]
  have hdeg : ∀ v : Fin 33, G395a.degree v = degVal v := by
    intro v
    rw [← G395a.card_neighborFinset_eq_degree, hnbr]
    revert v; decide
  -- 1. Compute |M| = 14 via degVal and freqVal
  have hf_val : ∀ v : Fin 33, f (degVal v) = freqVal (degVal v) := by
    intro v
    have h1 : f (degVal v) = (Finset.univ.filter fun w : Fin 33 => degVal w = degVal v).card := by
      simp only [f, hdeg]
    rw [h1]
    revert v; decide
  have hM_eq : M = Finset.univ.filter fun v : Fin 33 => 19 ≤ v.1 := by
    ext v
    simp only [M, hdeg, hf_val, Finset.mem_filter, Finset.mem_univ, true_and]
    revert v; decide
  have hM : M.card = 14 := by rw [hM_eq]; decide
  -- 2. Compute minDegree = 1, |Adᶜ| = 19, and matchingNumber(G[Adᶜ]) ≤ 9
  have hminDeg : G395a.minDegree = 1 := by
    apply le_antisymm
    · calc G395a.minDegree ≤ G395a.degree 19 := G395a.minDegree_le_degree 19
        _ = 1 := by rw [hdeg]; decide
    · obtain ⟨v, hv⟩ := G395a.exists_minimal_degree_vertex
      rw [hv, hdeg]
      have hall1 : ∀ u : Fin 33, 1 ≤ degVal u := by decide
      exact hall1 v
  have hAd_eq : Ad = Finset.univ.filter fun v : Fin 33 => 19 ≤ v.1 := by
    ext v
    simp only [Ad, hminDeg, hdeg, Finset.mem_filter, Finset.mem_univ, true_and]
    revert v; decide
  have hAdc_card : Adᶜ.card = 19 := by rw [hAd_eq]; decide
  have hmu1 : (G395a.induce (↑Adᶜ : Set (Fin 33))).matchingNumber ≤ 9 := by
    classical
    unfold SimpleGraph.matchingNumber
    apply csSup_le
    · refine ⟨0, ⊥, ?_, by simp⟩
      intro v hv
      simp at hv
    · rintro _ ⟨Msub, hM_match, rfl⟩
      have hcard := SimpleGraph.matching_card_bound
        (G395a.induce (↑Adᶜ : Set (Fin 33))) Msub hM_match
      have hcoe : Fintype.card (↑Adᶜ : Set (Fin 33)) = Adᶜ.card := Fintype.card_coe Adᶜ
      rw [hcoe, hAdc_card] at hcard
      have hle9 : Msub.edgeSet.toFinset.card ≤ 9 := by omega
      dsimp only
      exact_mod_cast hle9
  -- 3. N(A2) = {3, 6, 9, 12, 15, 18} is independent, so matchingNumber(G[N(A2)]) ≤ 0
  have hA2_eq : A2 = {7, 8, 16, 17} := by
    ext v
    simp only [A2, hdeg, Finset.mem_filter, Finset.mem_univ, true_and]
    revert v; decide
  have hNA2_eq : N A2 = {3, 6, 9, 12, 15, 18} := by
    ext v
    simp only [N, hA2_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    revert v; decide
  have hNA2_indep : ∀ u ∈ N A2, ∀ v ∈ N A2, ¬ G395a.Adj u v := by
    rw [hNA2_eq]; decide
  have hmu2 : (G395a.induce (↑(N A2) : Set (Fin 33))).matchingNumber ≤ 0 := by
    classical
    unfold SimpleGraph.matchingNumber
    apply csSup_le
    · refine ⟨0, ⊥, ?_, by simp⟩
      intro v hv
      simp at hv
    · rintro _ ⟨Msub, _, rfl⟩
      have hempty : Msub.edgeSet = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        intro he
        have hedge := Msub.edgeSet_subset he
        induction e using Sym2.ind with
        | _ x y => exact hNA2_indep x.1 x.2 y.1 y.2 hedge
      simp [hempty]
  -- 4. Helper: every copy of C_9 requires at least 5 vertices in any 2-dominating set D
  have c9_ge_five : ∀ {D : Finset (Fin 33)}, G395a.IsKDominating 2 D →
      ∀ {a0 a1 a2 b0 b1 b2 t1 t2 z : Fin 33},
        ({a0, a1, a2, b0, b1, b2, t1, t2, z} : Finset (Fin 33)).card = 9 →
        G395a.neighborFinset a0 = {b0, b1, b2} →
        G395a.neighborFinset a1 = {b0, b1, b2} →
        G395a.neighborFinset a2 = {b0, b1, t1} →
        G395a.neighborFinset b0 = {a0, a1, a2} →
        G395a.neighborFinset b1 = {a0, a1, a2} →
        G395a.neighborFinset b2 = {a0, a1, t2} →
        G395a.neighborFinset t1 = {a2, z} →
        G395a.neighborFinset t2 = {b2, z} →
        5 ≤ (D ∩ {a0, a1, a2, b0, b1, b2, t1, t2, z}).card := by
    intro D hD a0 a1 a2 b0 b1 b2 t1 t2 z hblock ha0 ha1 ha2 hb0 hb1 hb2 ht1 ht2
    have hdom : ∀ v ∉ D, 2 ≤ (D ∩ G395a.neighborFinset v).card := by
      intro v hv
      have h1 := hD v hv
      convert h1 using 2
      ext x
      simp [SimpleGraph.mem_neighborFinset]
    set ind : Fin 33 → ℕ := fun v => if v ∈ D then 1 else 0
    have hind_le : ∀ v, ind v ≤ 1 := fun v => by dsimp [ind]; split_ifs <;> omega
    have hcard_eq : (D ∩ {a0, a1, a2, b0, b1, b2, t1, t2, z}).card =
        ind a0 + ind a1 + ind a2 + ind b0 + ind b1 + ind b2 + ind t1 + ind t2 + ind z := by
      have hsum : (D ∩ {a0, a1, a2, b0, b1, b2, t1, t2, z}).card =
          ∑ v ∈ ({a0, a1, a2, b0, b1, b2, t1, t2, z} : Finset (Fin 33)), ind v := by
        rw [Finset.sum_ite_mem, Finset.inter_comm]
        simp
      rw [hsum]
      have hne : ∀ (x : Fin 33) (s : Finset (Fin 33)) (k : ℕ),
          (insert x s).card = k + 1 → s.card ≤ k → x ∉ s ∧ s.card = k := by
        intro x s k h1 h2
        by_cases hx : x ∈ s
        · rw [Finset.insert_eq_of_mem hx] at h1; omega
        · rw [Finset.card_insert_of_notMem hx] at h1; exact ⟨hx, by omega⟩
      have hc1 : ({a1, a2, b0, b1, b2, t1, t2, z} : Finset (Fin 33)).card ≤ 8 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp
      obtain ⟨hn0, c8⟩ := hne a0 _ 8 hblock hc1
      have hc2 : ({a2, b0, b1, b2, t1, t2, z} : Finset (Fin 33)).card ≤ 7 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp
      obtain ⟨hn1, c7⟩ := hne a1 _ 7 c8 hc2
      have hc3 : ({b0, b1, b2, t1, t2, z} : Finset (Fin 33)).card ≤ 6 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp
      obtain ⟨hn2, c6⟩ := hne a2 _ 6 c7 hc3
      have hc4 : ({b1, b2, t1, t2, z} : Finset (Fin 33)).card ≤ 5 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp
      obtain ⟨hn3, c5⟩ := hne b0 _ 5 c6 hc4
      have hc5 : ({b2, t1, t2, z} : Finset (Fin 33)).card ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp
      obtain ⟨hn4, c4⟩ := hne b1 _ 4 c5 hc5
      have hc6 : ({t1, t2, z} : Finset (Fin 33)).card ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp
      obtain ⟨hn5, c3⟩ := hne b2 _ 3 c4 hc6
      have hc7 : ({t2, z} : Finset (Fin 33)).card ≤ 2 := by
        refine (Finset.card_insert_le _ _).trans ?_; simp
      obtain ⟨hn6, c2⟩ := hne t1 _ 2 c3 hc7
      have hc8 : ({z} : Finset (Fin 33)).card ≤ 1 := by simp
      obtain ⟨hn7, _⟩ := hne t2 _ 1 c2 hc8
      rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
        Finset.sum_insert hn3, Finset.sum_insert hn4, Finset.sum_insert hn5,
        Finset.sum_insert hn6, Finset.sum_insert hn7, Finset.sum_singleton]
      omega
    have hins : ∀ (x : Fin 33) (s : Finset (Fin 33)),
        ∑ u ∈ insert x s, ind u ≤ ind x + ∑ u ∈ s, ind u := by
      intro x s
      by_cases hx : x ∈ s
      · rw [Finset.insert_eq_of_mem hx]; omega
      · rw [Finset.sum_insert hx]
    have hle3 : ∀ x y w : Fin 33,
        (D ∩ ({x, y, w} : Finset (Fin 33))).card ≤ ind x + ind y + ind w := by
      intro x y w
      calc (D ∩ {x, y, w}).card
          = ∑ u ∈ ({x, y, w} : Finset (Fin 33)), ind u := by
            rw [Finset.sum_ite_mem, Finset.inter_comm]; simp
        _ ≤ ind x + ∑ u ∈ ({y, w} : Finset (Fin 33)), ind u := hins x {y, w}
        _ ≤ ind x + (ind y + ∑ u ∈ ({w} : Finset (Fin 33)), ind u) :=
            Nat.add_le_add_left (hins y {w}) _
        _ = ind x + ind y + ind w := by simp; omega
    have hle2 : ∀ x y : Fin 33, (D ∩ ({x, y} : Finset (Fin 33))).card ≤ ind x + ind y := by
      intro x y
      calc (D ∩ {x, y}).card
          = ∑ u ∈ ({x, y} : Finset (Fin 33)), ind u := by
            rw [Finset.sum_ite_mem, Finset.inter_comm]; simp
        _ ≤ ind x + ∑ u ∈ ({y} : Finset (Fin 33)), ind u := hins x {y}
        _ = ind x + ind y := by simp
    have c_a0 : 2 ≤ 2 * ind a0 + ind b0 + ind b1 + ind b2 := by
      by_cases h : a0 ∈ D
      · have h0 : ind a0 = 1 := by simp [ind, h]
        omega
      · have h1 : 2 ≤ ind b0 + ind b1 + ind b2 :=
          (hdom a0 h).trans (by rw [ha0]; exact hle3 b0 b1 b2)
        have h2 : ind a0 = 0 := by simp [ind, h]
        omega
    have c_a1 : 2 ≤ 2 * ind a1 + ind b0 + ind b1 + ind b2 := by
      by_cases h : a1 ∈ D
      · have h0 : ind a1 = 1 := by simp [ind, h]
        omega
      · have h1 : 2 ≤ ind b0 + ind b1 + ind b2 :=
          (hdom a1 h).trans (by rw [ha1]; exact hle3 b0 b1 b2)
        have h2 : ind a1 = 0 := by simp [ind, h]
        omega
    have c_a2 : 2 ≤ 2 * ind a2 + ind b0 + ind b1 + ind t1 := by
      by_cases h : a2 ∈ D
      · have h0 : ind a2 = 1 := by simp [ind, h]
        omega
      · have h1 : 2 ≤ ind b0 + ind b1 + ind t1 :=
          (hdom a2 h).trans (by rw [ha2]; exact hle3 b0 b1 t1)
        have h2 : ind a2 = 0 := by simp [ind, h]
        omega
    have c_b0 : 2 ≤ 2 * ind b0 + ind a0 + ind a1 + ind a2 := by
      by_cases h : b0 ∈ D
      · have h0 : ind b0 = 1 := by simp [ind, h]
        omega
      · have h1 : 2 ≤ ind a0 + ind a1 + ind a2 :=
          (hdom b0 h).trans (by rw [hb0]; exact hle3 a0 a1 a2)
        have h2 : ind b0 = 0 := by simp [ind, h]
        omega
    have c_b1 : 2 ≤ 2 * ind b1 + ind a0 + ind a1 + ind a2 := by
      by_cases h : b1 ∈ D
      · have h0 : ind b1 = 1 := by simp [ind, h]
        omega
      · have h1 : 2 ≤ ind a0 + ind a1 + ind a2 :=
          (hdom b1 h).trans (by rw [hb1]; exact hle3 a0 a1 a2)
        have h2 : ind b1 = 0 := by simp [ind, h]
        omega
    have c_b2 : 2 ≤ 2 * ind b2 + ind a0 + ind a1 + ind t2 := by
      by_cases h : b2 ∈ D
      · have h0 : ind b2 = 1 := by simp [ind, h]
        omega
      · have h1 : 2 ≤ ind a0 + ind a1 + ind t2 :=
          (hdom b2 h).trans (by rw [hb2]; exact hle3 a0 a1 t2)
        have h2 : ind b2 = 0 := by simp [ind, h]
        omega
    have c_t1 : 2 ≤ 2 * ind t1 + ind a2 + ind z := by
      by_cases h : t1 ∈ D
      · have h0 : ind t1 = 1 := by simp [ind, h]
        omega
      · have h1 : 2 ≤ ind a2 + ind z := (hdom t1 h).trans (by rw [ht1]; exact hle2 a2 z)
        have h2 : ind t1 = 0 := by simp [ind, h]
        omega
    have c_t2 : 2 ≤ 2 * ind t2 + ind b2 + ind z := by
      by_cases h : t2 ∈ D
      · have h0 : ind t2 = 1 := by simp [ind, h]
        omega
      · have h1 : 2 ≤ ind b2 + ind z := (hdom t2 h).trans (by rw [ht2]; exact hle2 b2 z)
        have h2 : ind t2 = 0 := by simp [ind, h]
        omega
    have l0 := hind_le a0; have l1 := hind_le a1; have l2 := hind_le a2
    have l3 := hind_le b0; have l4 := hind_le b1; have l5 := hind_le b2
    have l6 := hind_le t1; have l7 := hind_le t2; have l8 := hind_le z
    rw [hcard_eq]
    omega
  -- 5. Prove 24 ≤ G395a.kDominationNumber 2
  have hkdom : 24 ≤ G395a.kDominationNumber 2 := by
    unfold SimpleGraph.kDominationNumber
    apply le_csInf
    · exact ⟨33, Finset.univ, by simp [IsKDominating], by simp⟩
    · rintro n ⟨D, hD, rfl⟩
      set leaves : Finset (Fin 33) := Finset.univ.filter fun v => 19 ≤ v.1
      set b1 : Finset (Fin 33) := {1, 2, 3, 4, 5, 6, 7, 8, 9}
      set b2 : Finset (Fin 33) := {10, 11, 12, 13, 14, 15, 16, 17, 18}
      have hleaves_sub : leaves ⊆ D := by
        intro v hv
        by_contra hvD
        have h2 := hD v hvD
        have hv19 : 19 ≤ v.1 := (Finset.mem_filter.mp hv).2
        have hdeg1 : G395a.degree v = 1 := by
          rw [hdeg]
          unfold degVal
          have h0 : ¬ (v.1 == 0) := by simp; omega
          have h1 : ¬ (v.1 == 7 || v.1 == 8 || v.1 == 16 || v.1 == 17) := by simp; omega
          simp [h0, h1, hv19]
        have hle : (D.filter (G395a.Adj v)).card ≤ G395a.degree v := by
          rw [← G395a.card_neighborFinset_eq_degree]
          apply Finset.card_le_card
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hx).2
        omega
      have hleaves_card : 14 ≤ (D ∩ leaves).card := by
        rw [Finset.inter_eq_right.mpr hleaves_sub]
        have : leaves.card = 14 := by decide
        omega
      have hb1_card : 5 ≤ (D ∩ b1).card :=
        c9_ge_five hD (by decide)
          (by rw [hnbr]; decide) (by rw [hnbr]; decide) (by rw [hnbr]; decide)
          (by rw [hnbr]; decide) (by rw [hnbr]; decide) (by rw [hnbr]; decide)
          (by rw [hnbr]; decide) (by rw [hnbr]; decide)
      have hb2_card : 5 ≤ (D ∩ b2).card :=
        c9_ge_five hD (by decide)
          (by rw [hnbr]; decide) (by rw [hnbr]; decide) (by rw [hnbr]; decide)
          (by rw [hnbr]; decide) (by rw [hnbr]; decide) (by rw [hnbr]; decide)
          (by rw [hnbr]; decide) (by rw [hnbr]; decide)
      have hdisj12 : Disjoint (D ∩ b1) (D ∩ b2) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right (by decide))
      have hdisjl : Disjoint (D ∩ leaves) ((D ∩ b1) ∪ (D ∩ b2)) := by
        rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right (by decide)),
          Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right (by decide))⟩
      have hsub : (D ∩ leaves) ∪ ((D ∩ b1) ∪ (D ∩ b2)) ⊆ D := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_inter] at hx
        rcases hx with ⟨hxD, _⟩ | ⟨hxD, _⟩ | ⟨hxD, _⟩ <;> exact hxD
      have htot := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisjl, Finset.card_union_of_disjoint hdisj12] at htot
      omega
  have hkdom_real : (24 : ℝ) ≤ (G395a.kDominationNumber 2 : ℝ) := by exact_mod_cast hkdom
  rw [hM] at hspec
  norm_num at hspec
  linarith

end WrittenOnTheWallII.GraphConjecture395a
