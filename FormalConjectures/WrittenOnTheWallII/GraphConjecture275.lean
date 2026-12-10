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
# Written on the Wall II - Conjecture 275

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture275

open SimpleGraph

/-- Four internally disjoint paths `0 - i - (i + 4) - 1` for `i = 2, 3, 4, 5`. -/
abbrev wowii275Counterexample : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun i j =>
  (i.val = 0 ∧ 2 ≤ j.val ∧ j.val ≤ 5) ∨ (2 ≤ i.val ∧ i.val ≤ 5 ∧ j.val = i.val + 4) ∨
    (6 ≤ i.val ∧ j.val = 1)

instance : DecidableRel wowii275Counterexample.Adj := fun i j => by
  unfold wowii275Counterexample; simp only [fromRel_adj]; infer_instance

/-- The counterexample is connected. -/
@[category test, AMS 5]
theorem wowii275Counterexample_connected : wowii275Counterexample.Connected := by decide

/-- The counterexample has no cycle of length $3$, $4$ or $5$. -/
@[category test, AMS 5]
theorem wowii275Counterexample_noShort : ∀ n ∈ ({3, 4, 5} : Finset ℕ), ∀ a : Fin 10,
    ∀ w ∈ wowii275Counterexample.finsetWalkLength n a a,
      ¬ (w.edges.Nodup ∧ w.support.tail.Nodup) := by
  decide

/-- Every cycle of the counterexample has length at least $6$. -/
@[category test, AMS 5]
theorem wowii275Counterexample_egirth_ge : 6 ≤ wowii275Counterexample.egirth := by
  rw [le_egirth]
  intro a w hw
  have h3 := hw.three_le_length
  by_contra hlt
  rw [not_le] at hlt
  norm_cast at hlt
  have hlen : w.length ∈ ({3, 4, 5} : Finset ℕ) := by simp; omega
  exact wowii275Counterexample_noShort _ hlen a w (mem_finsetWalkLength_iff.2 rfl)
    ⟨hw.edges_nodup, hw.support_nodup⟩

/-- The cycle `0 - 2 - 6 - 1 - 7 - 3 - 0`. -/
def wowii275Cycle : wowii275Counterexample.Walk 0 0 :=
  .cons (by decide : wowii275Counterexample.Adj 0 2) <|
  .cons (by decide : wowii275Counterexample.Adj 2 6) <|
  .cons (by decide : wowii275Counterexample.Adj 6 1) <|
  .cons (by decide : wowii275Counterexample.Adj 1 7) <|
  .cons (by decide : wowii275Counterexample.Adj 7 3) <|
  .cons (by decide : wowii275Counterexample.Adj 3 0) .nil

/-- `wowii275Cycle` is a cycle. -/
@[category test, AMS 5]
theorem wowii275Cycle_isCycle : wowii275Cycle.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨by decide, by simp [wowii275Cycle], by decide⟩

/-- The counterexample has girth $6$. -/
@[category test, AMS 5]
theorem wowii275Counterexample_girth : wowii275Counterexample.girth = 6 := by
  have h1 := le_egirth.mp le_rfl _ _ wowii275Cycle_isCycle
  have h2 : wowii275Counterexample.egirth = 6 :=
    le_antisymm (by simpa [wowii275Cycle] using h1) wowii275Counterexample_egirth_ge
  simp [girth, h2]

/-- Adjacency in the square of the counterexample, by breadth-first search distance. -/
@[category test, AMS 5]
theorem wowii275Counterexample_sq_adj (u v : Fin 10) :
    (graphSquare wowii275Counterexample).Adj u v ↔
      u ≠ v ∧ computable_dist wowii275Counterexample u v ≤ 2 := by
  simp only [graphSquare]
  rw [← (wowii275Counterexample_connected.preconnected u v).coe_dist_eq_edist,
    dist_eq_computable]
  norm_cast

open scoped Classical in
/-- Every vertex of the counterexample has at least $6$ vertices within distance $2$. -/
@[category test, AMS 5]
theorem wowii275Counterexample_sq_minDegree :
    6 ≤ (graphSquare wowii275Counterexample).minDegree := by
  apply le_minDegree_of_forall_le_degree
  intro v
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simp only [wowii275Counterexample_sq_adj]
  revert v
  decide

/-- The counterexample has total domination number at most $4$. -/
@[category test, AMS 5]
theorem wowii275Counterexample_gt : wowii275Counterexample.totalDominationNumber ≤ 4 := by
  have h : ∀ v, ∃ w ∈ ({0, 1, 2, 6} : Finset (Fin 10)), wowii275Counterexample.Adj v w := by
    decide
  refine Nat.sInf_le ⟨{0, 1, 2, 6}, ⟨fun v => ?_, by decide⟩⟩
  obtain ⟨w, hw, hadj⟩ := h v
  exact ⟨w, by simpa using hw, hadj⟩

open scoped Classical in
/--
WOWII [Conjecture 275](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\mathrm{girth}(G) \ge 6$,
$$\gamma_t(G) \ge \delta(G^2) - 1,$$
where $\gamma_t(G)$ is the total domination number and $\delta(G^2)$ is the minimum degree of the
square of $G$. Here $\mathrm{girth}(G)$ is the length of a shortest cycle, and
`SimpleGraph.girth` is $0$ for an acyclic graph, so trees are excluded.

The claim is false. Let $G$ consist of two vertices $a$ and $b$ joined by four internally disjoint
paths of length $3$ (`wowii275Counterexample`), so $n = 10$ and $\mathrm{girth}(G) = 6$. Then
$\gamma_t(G) = 4$, while every vertex has at least $6$ vertices within distance $2$, so
$\delta(G^2) - 1 = 5$.
-/
@[category research solved, AMS 5]
theorem conjecture275 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      G.Connected → 6 ≤ G.girth →
      ((graphSquare G).minDegree : ℤ) - 1 ≤ G.totalDominationNumber := by
  intro h
  have h1 := h (Fin 10) wowii275Counterexample wowii275Counterexample_connected
    wowii275Counterexample_girth.ge
  have h2 : 6 ≤ (graphSquare wowii275Counterexample).minDegree := by
    convert wowii275Counterexample_sq_minDegree
  have h3 := wowii275Counterexample_gt
  omega

end WrittenOnTheWallII.GraphConjecture275
