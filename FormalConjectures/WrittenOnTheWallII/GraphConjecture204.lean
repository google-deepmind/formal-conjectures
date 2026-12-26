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
# Written on the Wall II - Conjecture 204

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture204

open SimpleGraph

/--
WOWII [Conjecture 204](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$\mathrm{circ}_{\mathrm{ind}}(G) \ge 2 + \mathrm{median}(\overline{G}),$$
where $\mathrm{circ}_{\mathrm{ind}}(G)$ is the number of vertices of a largest induced cycle and
$\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement.

The claim is false. Take the bipartite graph with parts $\{a, b, c\}$ and $\{x_1, \dots, x_5\}$,
where $x_1$ and $x_2$ are adjacent to $a$, $b$ and $c$, and $x_3$, $x_4$, $x_5$ are adjacent to
$\{a, b\}$, $\{a, c\}$, $\{b, c\}$ ($8$ vertices). The parts differ in size by $2$, so there is no
Hamiltonian path. The cycle $a x_3 b x_5 c x_4$ is induced, and the median degree of the complement
is $4$.
-/
@[category research solved, AMS 5]
theorem conjecture204 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro h
  let G := fromRel fun u v : Fin 8 => u.val < 3 ∧ 3 ≤ v.val ∧ v.val ≠ u.val + 5
  have hc : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨3, fun v => ?_⟩
    have cover : ∀ v, G.Adj 3 v ∨ ∃ w, G.Adj 3 w ∧ G.Adj w v := by decide
    rcases cover v with hv | ⟨w, hw, hv⟩
    · exact hv.reachable
    · exact hw.reachable.trans hv.reachable
  have hd : Gᶜ.degreeSequence = [3, 3, 3, 4, 4, 5, 5, 5] := by
    have hm : (Finset.univ.val.map fun v => Gᶜ.degree v) =
        ↑([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ) := by decide
    rw [degreeSequence, hm, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≤ ·) (by decide)
  have hcycle : 6 ≤ sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} := by
    apply le_csSup
    · refine ⟨8, ?_⟩
      rintro k ⟨_, ⟨e⟩⟩
      simpa using Fintype.card_le_of_injective _ e.injective
    let f : Fin 6 → Fin 8 := ![0, 7, 1, 5, 2, 6]
    have hf : ∀ u v, G.Adj (f u) (f v) ↔ (cycleGraph 6).Adj u v := by decide
    exact ⟨by decide, ⟨⟨⟨f, by unfold Function.Injective; decide⟩, hf _ _⟩⟩⟩
  obtain ⟨a, b, p, hp⟩ := h (Fin 8) G hc (by decide) (by
    refine le_trans ?_ (Nat.cast_le.mpr hcycle)
    norm_num [hd, List.getD])
  -- The four disjoint edges in alternating positions must all meet the smaller part.
  have hlen : p.length = 7 := by simpa using hp.length_eq
  have pick (i : Fin 4) : ∃ j : ℕ, 2 * i.val ≤ j ∧ j ≤ 2 * i.val + 1 ∧ (p.getVert j).val < 3 := by
    have cover : ∀ u v, G.Adj u v → u.val < 3 ∨ v.val < 3 := by decide
    rcases cover _ _ (p.adj_getVert_succ (i := 2 * i.val) (by omega)) with hu | hv
    · exact ⟨_, le_rfl, Nat.le_succ _, hu⟩
    · exact ⟨_, Nat.le_succ _, le_rfl, hv⟩
  choose j hj hk hl using pick
  let g (i : Fin 4) : Fin 3 := ⟨_, hl i⟩
  have hg : Function.Injective g := by
    intro i k hik
    have he : p.getVert (j i) = p.getVert (j k) := Fin.ext (congrArg (@Fin.val 3) hik)
    have := hp.isPath.getVert_injOn (by simp; grind) (by simp; grind) he
    grind
  exact (by decide : ¬ Fintype.card (Fin 4) ≤ Fintype.card (Fin 3))
    (Fintype.card_le_of_injective _ hg)

end WrittenOnTheWallII.GraphConjecture204
