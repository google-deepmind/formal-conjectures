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
# Written on the Wall II - Conjecture 128

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture128

open SimpleGraph

/--
WOWII [Conjecture 128](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a connected bipartite graph $G$ with sides $X$ and $Y$, $|X| \le |Y|$,
$$\mu(G) \ge \min\{\mathrm{freq}(\delta(G)), \mathrm{freq}(\sigma(G)), \Delta(Y)\},$$
where $\mu(G)$ is the matching number, $\mathrm{freq}(k)$ is the number of vertices of degree $k$,
$\delta(G)$ and $\sigma(G)$ are the smallest and second smallest entries of the degree sequence,
and $\Delta(Y)$ is the largest degree of a vertex of $Y$.

The claim is false. Take the double star with two adjacent centres and two leaves at each centre
($6$ vertices). Both sides have $3$ vertices and contain a centre, so $\Delta(Y) = 3$ for either
choice of $X$. Here $\mu = 2$, while four vertices have degree $1 = \delta = \sigma$, so the right
side is $3$.
-/
@[category research solved, AMS 5]
theorem conjecture128 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        G.matchingNumber := by
  intro h
  let G := fromRel fun u v : Fin 6 =>
    (u = 0 ∧ v ∈ ({1, 2, 3} : Finset (Fin 6))) ∨ (u = 1 ∧ v ∈ ({4, 5} : Finset (Fin 6)))
  have hc : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0, fun v => ?_⟩
    have h01 : G.Adj 0 1 := by decide
    have cover : ∀ w, w = 0 ∨ G.Adj 0 w ∨ G.Adj 1 w := by decide
    rcases cover v with rfl | hv | hv
    · exact .rfl
    · exact hv.reachable
    · exact h01.reachable.trans hv.reachable
  specialize h (Fin 6) G {0, 4, 5} hc (by decide) (by decide) (by decide)
  have h3 : (3 : ℝ) ≤ G.matchingNumber := by
    refine le_trans ?_ h
    norm_cast
    have hd : G.degreeSequence = [1, 1, 1, 1, 3, 3] := by
      have hm : (Finset.univ.val.map fun v => G.degree v) =
          ↑([1, 1, 1, 1, 3, 3] : List ℕ) := by decide
      rw [degreeSequence, hm, Multiset.coe_sort]
      exact List.mergeSort_eq_self (· ≤ ·) (by decide)
    rw [hd]
    decide
  suffices G.matchingNumber ≤ 2 by linarith
  classical
  refine csSup_le ⟨_, ⊥, ?_, rfl⟩ ?_
  · simp [Subgraph.IsMatching]
  rintro _ ⟨M, hM, rfl⟩
  change M.IsMatching at hM
  let f (u : Fin 6) := if hu : u ∈ M.verts then (hM.toEdge ⟨u, hu⟩).val else s(u, u)
  have hf {u v} (ha : M.Adj u v) : f u = s(u, v) := by
    simp only [f, dite_eq_left ha.fst_mem, hM.toEdge_eq_of_adj ha]
  let C : Finset (Fin 6) := {0, 1}
  have hsub : M.edgeSet.toFinset ⊆ C.image f := by
    rintro ⟨u, v⟩ he
    have ha : M.Adj u v := Set.mem_toFinset.mp he
    have cover : ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C := by decide
    rcases cover u v (M.adj_sub ha) with hu | hv
    · exact Finset.mem_image.mpr ⟨u, hu, hf ha⟩
    · exact Finset.mem_image.mpr ⟨v, hv, (hf ha.symm).trans (Sym2.eq_swap ..)⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hC : C.card = 2 := by decide
  rw [hC] at hcard
  dsimp only
  exact_mod_cast hcard

end WrittenOnTheWallII.GraphConjecture128
