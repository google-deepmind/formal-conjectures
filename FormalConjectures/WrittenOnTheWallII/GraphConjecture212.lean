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
# Written on the Wall II - Conjecture 212

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture212

open SimpleGraph

/--
WOWII [Conjecture 212](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$2 \bigl(\mathrm{median}(\overline{G}) - 1\bigr) \le |N(A) \setminus A|,$$
where $\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement
$\overline{G}$ (the mean of the two middle entries when $n$ is even), $A$ is the set of vertices of
minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex of $A$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}5$, $0\text{-}6$,
$0\text{-}7$, $0\text{-}8$, $0\text{-}9$, $0\text{-}10$, $1\text{-}6$, $1\text{-}7$, $2\text{-}9$,
$2\text{-}10$, $3\text{-}9$, $3\text{-}10$, $4\text{-}9$, $4\text{-}10$, $5\text{-}8$, $6\text{-}7$,
$6\text{-}8$, $6\text{-}9$, $6\text{-}10$, $7\text{-}8$, $7\text{-}9$, $7\text{-}10$, $8\text{-}9$,
$8\text{-}10$. Removing $9$ and $10$ leaves four components, three of them the single vertices $2$,
$3$ and $4$, so there is no Hamiltonian path. The complement has median degree $4$, and
$A = \{1, \dots, 5\}$ with $N(A) \setminus A = \{0, 6, 7, 8, 9, 10\}$, so the condition reads
$6 \le 6$.
-/
@[category research solved, AMS 5]
theorem conjecture212 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro h
  -- Relabel the vertices in order of decreasing degree, with the cut pair first.
  let G := fromRel fun u v : Fin 11 =>
    (u.val < 2 ∧ (2 ≤ v.val ∧ v.val < 6 ∨ 8 ≤ v.val)) ∨
    (2 ≤ u.val ∧ u.val < 6 ∧ (2 ≤ v.val ∧ v.val < 6 ∨ v.val = u.val / 2 + 5))
  have hc : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0, fun v => ?_⟩
    have cover : ∀ v, G.Adj 0 v ∨ ∃ w, G.Adj 0 w ∧ G.Adj w v := by decide
    rcases cover v with hv | ⟨w, hw, hv⟩
    · exact hv.reachable
    · exact hw.reachable.trans hv.reachable
  have hd : Gᶜ.degreeSequence = [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] := by
    change Gᶜ.degreeMultiset.sort (· ≤ ·) = _
    have hm : Gᶜ.degreeMultiset = ↑([3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] : List ℕ) := by decide +kernel
    rw [hm, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) (by decide)
  obtain ⟨a, b, p, hp⟩ := h (Fin 11) G hc (by decide) (by
    refine le_trans (b := ((6 : ℕ) : ℝ)) ?_ (Nat.cast_le.mpr (by decide +kernel))
    norm_num [hd, List.getD])
  -- Each component starts at the first vertex or immediately after 0 or 1.
  let label (v : Fin 11) := max v.val 7
  let nextLabel (v : Fin 11) := label (p.getVert ((hp.getVertEquiv.symm v).val + 1))
  let S : Finset ℕ := {label a, nextLabel 0, nextLabel 1}
  have visits (i : ℕ) (hi : i ≤ p.length) (hv : 2 ≤ (p.getVert i).val) :
      label (p.getVert i) ∈ S := by
    induction i with
    | zero => simp [S]
    | succ i ih =>
      have step : ∀ u v, G.Adj u v → 2 ≤ v.val →
          u = 0 ∨ u = 1 ∨ (2 ≤ u.val ∧ label u = label v) := by decide
      have he : nextLabel (p.getVert i) = label (p.getVert (i + 1)) := by
        let j : Fin p.support.length := ⟨i, by simp; omega⟩
        change label (p.getVert ((hp.getVertEquiv.symm (hp.getVertEquiv j)).val + 1)) = _
        rw [Equiv.symm_apply_apply]
      rcases step _ _ (p.adj_getVert_succ hi) hv with h0 | h1 | ⟨hu, heq⟩
      · rw [← he, h0]; simp [S]
      · rw [← he, h1]; simp [S]
      · exact heq ▸ ih (by omega) hu
  have mem (v : Fin 11) (hv : 2 ≤ v.val) : label v ∈ S := by
    obtain ⟨i, rfl⟩ := hp.getVertEquiv.surjective v
    exact visits i.val (by have := i.isLt; simp at this; omega) hv
  have sub : ({7, 8, 9, 10} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem 7 (by decide), mem 8 (by decide), mem 9 (by decide), mem 10 (by decide)⟩
  exact (by decide : ¬ ({7, 8, 9, 10} : Finset ℕ).card ≤ 3)
    ((Finset.card_le_card sub).trans Finset.card_le_three)

end WrittenOnTheWallII.GraphConjecture212
