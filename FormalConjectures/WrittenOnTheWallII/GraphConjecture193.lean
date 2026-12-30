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
# Written on the Wall II - Conjecture 193

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture193

open SimpleGraph

/--
WOWII [Conjecture 193](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$1 + \Sigma(\overline{G}) \le |\{v : \lambda(v) = \lambda_{\max}(G)\}|,$$
where $\Sigma(\overline{G})$ is the second largest entry of the degree sequence of the complement,
$\lambda(v)$ is the independence number of the subgraph induced by the neighbours of $v$, and
$\lambda_{\max}(G)$ is its largest value.

The claim is false. Take two copies of the $8$-cycle $u_0 \dots u_7$ with the chords $u_1 u_7$ and
$u_3 u_5$. Join the two copies of $u_0$ by a path of length $2$, and do the same for the two copies
of $u_4$ ($18$ vertices). This graph has no Hamiltonian path. Every vertex has $\lambda(v) = 2$, so
the right side is $18$, and $\Sigma(\overline{G}) = 15$.
-/
@[category research solved, AMS 5]
theorem conjecture193 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      1 + (degreeSequence Gᶜ).getD (Fintype.card α - 2) 0 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro h
  -- Join 0 to the subdivision vertex of an edge in each of three copies of K₃,₃.
  let arm (v : Fin 22) := (v.val - 1) / 7
  let pos (v : Fin 22) := (v.val - 1) % 7
  let G := fromRel fun u v : Fin 22 => decide (
    (u = 0 ∧ pos v = 0) ∨ (u ≠ 0 ∧ v ≠ 0 ∧ arm u = arm v ∧
      (pos u = 0 ∧ pos v ∈ [1, 2] ∨ pos u = 1 ∧ pos v ∈ [3, 4] ∨
        pos u ∈ [2, 3, 4] ∧ 5 ≤ pos v))) = true
  have hc : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0, fun v => ?_⟩
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      have prev : ∀ v, v = 0 ∨ ∃ u < v, G.Adj u v := by decide +kernel
      rcases prev v with rfl | ⟨u, hu, huv⟩
      · exact .rfl
      · exact (ih u hu).trans huv.reachable
  have hd : ∀ v, G.degree v = 3 := by decide +kernel
  have hi (v : Fin 22) : G.indepNeighborsCard v = 3 := by
    have ht : ∀ x y, G.Adj x y → ∀ z, G.Adj x z → ¬G.Adj y z := by decide +kernel
    rw [indepNeighborsCard, ← hd v, ← card_neighborSet_eq_degree, ← Finset.card_univ]
    exact ((G.induce (G.neighborSet v)).maximumIndepSet_card_eq_indepNum _
      ⟨fun x _ y _ _ => ht v x x.prop y y.prop,
        fun t _ => Finset.card_le_card (Finset.subset_univ t)⟩).symm
  obtain ⟨a, b, p, hp⟩ := h (Fin 22) G hc (by decide) (by
    simp only [degreeSequence, degree_compl, hd, Multiset.map_const', ← Multiset.coe_replicate,
      Multiset.coe_sort, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    rw [List.mergeSort_eq_self _ (by decide)]
    norm_num [hi, List.getD])
  -- An arm can only be entered at the start or immediately after 0.
  let j := hp.getVertEquiv.symm 0
  have visits (i : ℕ) (hi : i ≤ p.length) (hv : p.getVert i ≠ 0) :
      arm (p.getVert i) = arm a ∨ arm (p.getVert i) = arm (p.getVert (j.val + 1)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : ∀ u v, G.Adj u v → v ≠ 0 → u = 0 ∨ arm v = arm u := by decide +kernel
      by_cases hu : p.getVert i = 0
      · have hij : (⟨i, by simp; omega⟩ : Fin p.support.length) = j :=
          hp.getVertEquiv.injective (hu.trans (hp.getVertEquiv.apply_symm_apply 0).symm)
        exact Or.inr (by rw [← hij])
      · rw [(step _ _ (p.adj_getVert_succ hi) hv).resolve_left hu]
        exact ih (by omega) hu
  have miss : ∀ x y, ∃ z, z ≠ 0 ∧ arm z ≠ arm x ∧ arm z ≠ arm y := by decide +kernel
  obtain ⟨z, hz, hx, hy⟩ := miss a (p.getVert (j.val + 1))
  obtain ⟨i, rfl⟩ := hp.getVertEquiv.surjective z
  exact hy ((visits i.val (by have := i.isLt; simp at this; omega) hz).resolve_left hx)

end WrittenOnTheWallII.GraphConjecture193
