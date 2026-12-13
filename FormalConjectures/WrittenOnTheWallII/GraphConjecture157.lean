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
# Written on the Wall II - Conjecture 157

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) listed this conjecture as open. It is true: taking a
breadth-first spanning tree `T` rooted at a center `v₀` attaining the maximum in the right-hand
side, every pendant vertex of `G` and every non-isolated vertex of `G[R(v₀)]` is a leaf of `T`,
and those two sets are disjoint because every non-isolated vertex of `G[R(v₀)]` has a neighbour in
`R(v₀)` and a parent at distance `rad(G) - 1`. By handshaking, `2 * |E(R(v₀))| ≤ |R'(v₀)|²`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture157

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/--
WOWII [Conjecture 157](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$,
$$L_s(G) \ge f_1(G) + \sqrt{2 \max \{ |E(R(v))| : v \text{ a center of } G \}},$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $f_1(G)$ is the number of
vertices of degree one, $R(v)$ is the set of vertices at distance $\operatorname{rad}(G)$ from
$v$, and $E(R(v))$ is the set of edges with both ends in $R(v)$.
-/
@[category research solved, AMS 5]
theorem conjecture157 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : α) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G := by
  classical
  intro R maxE
  obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
  obtain ⟨v₀, hv₀C, hmaxE⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter fun v => G.eccent v = G.radius)
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩ (fun v => (internalEdges G (R v)).card)
  have hv₀ : G.eccent v₀ = G.radius := (Finset.mem_filter.mp hv₀C).2
  obtain ⟨T, _, hTG, hT, hpar, hfar⟩ := h.exists_bfs_spanningTree v₀
  let R' : Finset α := (R v₀).filter fun w => ∃ u ∈ R v₀, G.Adj w u
  have hR'_ne : ∀ w ∈ R', w ≠ v₀ := fun w hw hEq => by
    subst hEq
    obtain ⟨hwR, u, huR, hadj⟩ := Finset.mem_filter.mp hw
    have h0 : (G.dist w u : ℕ∞) = 0 :=
      (Finset.mem_filter.mp huR).2.trans ((Finset.mem_filter.mp hwR).2.symm.trans (by simp))
    exact hadj.ne (h.dist_eq_zero_iff.mp (by exact_mod_cast h0))
  have hdisj : Disjoint (pendantVertices G) R' := Finset.disjoint_left.mpr fun w hwp hwR' => by
    obtain ⟨hwR, u, huR, hadj⟩ := Finset.mem_filter.mp hwR'
    obtain ⟨p, hpadj, hpdist⟩ := hpar w (hR'_ne w hwR')
    have hpu : p ≠ u := fun hEq => by
      have : G.dist v₀ w = G.dist v₀ u := by
        exact_mod_cast (Finset.mem_filter.mp hwR).2.trans (Finset.mem_filter.mp huR).2.symm
      rw [hEq] at hpdist; omega
    have hsub : ({p, u} : Finset α) ⊆ G.neighborFinset w := by
      simp [Finset.insert_subset_iff, hpadj, hadj]
    have h2 : 2 ≤ G.degree w := (Finset.card_pair hpu).symm.trans_le <|
      (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree w)
    have h1 : G.degree w = 1 := (Finset.mem_filter.mp hwp).2
    omega
  have hsub_leaves : pendantVertices G ∪ R' ⊆ Finset.univ.filter fun w => T.degree w = 1 := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rcases Finset.mem_union.mp hw with hwp | hwR'
    · have h1 : G.degree w = 1 := (Finset.mem_filter.mp hwp).2
      have hle : T.degree w ≤ 1 := h1 ▸ SimpleGraph.degree_le_of_le hTG
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree w, h1]; decide)
      obtain ⟨_ | ⟨hadj, _⟩⟩ := hT.connected w y
      · exact absurd rfl ((G.mem_neighborFinset _ _).mp hy).ne
      · have : 0 < T.degree w := Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset _ _).mpr hadj⟩
        omega
    · exact hfar w (hR'_ne w hwR')
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hwR').1).2.trans hv₀.symm)
  have hcard : ((pendantVertices G).card : ℝ) + R'.card ≤ Ls G := by
    have h1 : (pendantVertices G).card + R'.card ≤
        (Finset.univ.filter fun w => T.degree w = 1).card :=
      (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub_leaves)
    exact (by exact_mod_cast h1 : ((pendantVertices G).card : ℝ) + R'.card ≤ _).trans
      (card_leaves_le_Ls hTG hT)
  have hsqrt : Real.sqrt (2 * (maxE : ℝ)) ≤ R'.card := by
    dsimp only [maxE]; rw [hmaxE]
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    let H := G.induce (R' : Set α)
    have hsub : internalEdges G (R v₀) ⊆ H.edgeFinset.image (Sym2.map Subtype.val) := by
      intro e he
      obtain ⟨heG, heR⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
        exact Finset.mem_image.mpr ⟨s(⟨a, Finset.mem_filter.mpr ⟨heR (by simp), b, heR (by simp),
          hadj⟩⟩, ⟨b, Finset.mem_filter.mpr ⟨heR (by simp), a, heR (by simp), hadj.symm⟩⟩),
          H.mem_edgeFinset.mpr hadj, rfl⟩
    have h2e : 2 * (internalEdges G (R v₀)).card ≤ R'.card ^ 2 := calc
      2 * (internalEdges G (R v₀)).card
          ≤ 2 * H.edgeFinset.card :=
            Nat.mul_le_mul_left 2 ((Finset.card_le_card hsub).trans Finset.card_image_le)
      _ = ∑ x : R', H.degree x := H.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _x : R', Fintype.card R' := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
      _ = R'.card ^ 2 := by simp [sq]
    exact_mod_cast h2e
  exact (add_le_add le_rfl hsqrt).trans hcard

end WrittenOnTheWallII.GraphConjecture157
