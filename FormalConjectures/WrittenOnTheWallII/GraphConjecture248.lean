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
# Written on the Wall II - Conjecture 248

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture248

open SimpleGraph

/-- The cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` with the ten pendant vertices `6, ..., 15` at `0`. -/
abbrev wowii248Counterexample : SimpleGraph (Fin 16) := SimpleGraph.fromRel fun i j =>
  (i.val < 6 ∧ j.val < 6 ∧ j.val = (i.val + 1) % 6) ∨ (i.val = 0 ∧ 6 ≤ j.val)

instance : DecidableRel wowii248Counterexample.Adj := fun i j => by
  unfold wowii248Counterexample; simp only [fromRel_adj]; infer_instance

/-- The counterexample is connected. -/
@[category test, AMS 5]
theorem wowii248Counterexample_connected : wowii248Counterexample.Connected := by decide

/-- The only neighbour of a pendant vertex is `0`. -/
@[category test, AMS 5]
theorem wowii248Counterexample_pendant :
    ∀ l z : Fin 16, 6 ≤ l.val → wowii248Counterexample.Adj l z → z = 0 := by
  decide

/-- The counterexample has no cycle of length $3$, $4$ or $5$. -/
@[category test, AMS 5]
theorem wowii248Counterexample_noShort : ∀ n ∈ ({3, 4, 5} : Finset ℕ), ∀ a : Fin 16,
    ∀ w ∈ wowii248Counterexample.finsetWalkLength n a a,
      ¬ (w.edges.Nodup ∧ w.support.tail.Nodup) := by
  decide +kernel

/-- Every cycle of the counterexample has length at least $6$. -/
@[category test, AMS 5]
theorem wowii248Counterexample_egirth_ge : 6 ≤ wowii248Counterexample.egirth := by
  rw [le_egirth]
  intro a w hw
  have h3 := hw.three_le_length
  by_contra hlt
  rw [not_le] at hlt
  norm_cast at hlt
  have hlen : w.length ∈ ({3, 4, 5} : Finset ℕ) := by simp; omega
  exact wowii248Counterexample_noShort _ hlen a w (mem_finsetWalkLength_iff.2 rfl)
    ⟨hw.edges_nodup, hw.support_nodup⟩

/-- The cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`. -/
def wowii248Cycle : wowii248Counterexample.Walk 0 0 :=
  .cons (by decide : wowii248Counterexample.Adj 0 1) <|
  .cons (by decide : wowii248Counterexample.Adj 1 2) <|
  .cons (by decide : wowii248Counterexample.Adj 2 3) <|
  .cons (by decide : wowii248Counterexample.Adj 3 4) <|
  .cons (by decide : wowii248Counterexample.Adj 4 5) <|
  .cons (by decide : wowii248Counterexample.Adj 5 0) .nil

/-- `wowii248Cycle` is a cycle. -/
@[category test, AMS 5]
theorem wowii248Cycle_isCycle : wowii248Cycle.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨by decide, by simp [wowii248Cycle], by decide⟩

/-- The counterexample has girth $6$. -/
@[category test, AMS 5]
theorem wowii248Counterexample_girth : wowii248Counterexample.girth = 6 := by
  have h1 := le_egirth.mp le_rfl _ _ wowii248Cycle_isCycle
  have h2 : wowii248Counterexample.egirth = 6 :=
    le_antisymm (by simpa [wowii248Cycle] using h1) wowii248Counterexample_egirth_ge
  simp [girth, h2]

/-- The counterexample has total domination number at most $4$. -/
@[category test, AMS 5]
theorem wowii248Counterexample_gt : wowii248Counterexample.totalDominationNumber ≤ 4 := by
  have h : ∀ v, ∃ w ∈ ({0, 1, 3, 4} : Finset (Fin 16)), wowii248Counterexample.Adj v w := by
    decide
  refine Nat.sInf_le ⟨{0, 1, 3, 4}, ⟨fun v => ?_, by decide⟩⟩
  obtain ⟨w, hw, hadj⟩ := h v
  exact ⟨w, by simpa using hw, hadj⟩

/-- A pendant vertex on a path with another vertex is a path neighbour of `0`. -/
@[category test, AMS 5]
theorem wowii248Counterexample_pendant_adj {u v l y : Fin 16}
    {p : wowii248Counterexample.Walk u v} (hl : 6 ≤ l.val)
    (hlp : l ∈ p.support) (hy : y ∈ p.support) (hly : l ≠ y) : p.toSubgraph.Adj 0 l := by
  obtain ⟨z, hz⟩ := Walk.exists_adj_toSubgraph_of_mem_support hlp hy hly
  have := wowii248Counterexample_pendant l z hl (p.toSubgraph.adj_sub hz)
  subst this
  exact hz.symm

/-- Every path cover of `wowii248Counterexample` has at least nine paths. -/
@[category test, AMS 5]
theorem wowii248Counterexample_card_le_of_isPathCover {P : Finset (Finset (Fin 16))}
    (hP : IsPathCover wowii248Counterexample P) : 9 ≤ P.card := by
  obtain ⟨hdisj, hcov, hpath⟩ := hP
  have hmem : ∀ x, ∃ s ∈ P, x ∈ s := fun x => by
    simpa using hcov (Finset.mem_univ x)
  obtain ⟨s0, hs0, h0⟩ := hmem 0
  obtain ⟨u0, v0, p0, hp0, hs0p⟩ := hpath s0 hs0
  let L : Finset (Fin 16) := Finset.univ.filter fun x => 6 ≤ x.val
  have hLcard : L.card = 10 := by decide
  -- At most two pendants lie on the path through `0`.
  have hLs0 : (L ∩ s0).card ≤ 2 := by
    have hsub : ((L ∩ s0 : Finset (Fin 16)) : Set (Fin 16)) ⊆ p0.toSubgraph.neighborSet 0 := by
      intro l hl
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, L, Finset.mem_filter,
        Finset.mem_univ, true_and] at hl
      have h0p : (0 : Fin 16) ∈ p0.support := by simpa [hs0p] using h0
      have hlp : l ∈ p0.support := by simpa [hs0p] using hl.2
      exact wowii248Counterexample_pendant_adj hl.1 hlp h0p (by rintro rfl; simp at hl)
    have := Set.ncard_le_ncard hsub (p0.finite_neighborSet_toSubgraph)
    rw [Set.ncard_coe_finset] at this
    exact this.trans (hp0.ncard_neighborSet_toSubgraph_le_two 0)
  -- Every other pendant forms a path on its own.
  have hsingle : ∀ l ∈ L \ s0, ({l} : Finset (Fin 16)) ∈ P.erase s0 := by
    intro l hl
    simp only [Finset.mem_sdiff, L, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨s, hs, hls⟩ := hmem l
    obtain ⟨u, v, p, -, hsp⟩ := hpath s hs
    have hsl : s = {l} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hls, fun y hy => ?_⟩
      by_contra hyl
      have hlp : l ∈ p.support := by simpa [hsp] using hls
      have hyp : y ∈ p.support := by simpa [hsp] using hy
      have h0s : (0 : Fin 16) ∈ s := by
        rw [hsp]
        simpa using p.mem_support_of_adj_toSubgraph
          (wowii248Counterexample_pendant_adj hl.1 hlp hyp (Ne.symm hyl))
      have hss0 : s = s0 := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj s hs s0 hs0 hne) h0s h0
      exact hl.2 (hss0 ▸ hls)
    refine Finset.mem_erase.2 ⟨?_, hsl ▸ hs⟩
    rintro rfl
    rw [Finset.mem_singleton] at h0
    subst h0
    exact absurd hl.1 (by decide)
  have himg : (L \ s0).image (fun l => ({l} : Finset (Fin 16))) ⊆ P.erase s0 := by
    intro s hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
    exact hsingle l hl
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_erase_of_mem hs0] at hcard
  have hsd : (L \ s0).card + (L ∩ s0).card = L.card := Finset.card_sdiff_add_card_inter L s0
  omega

/-- The counterexample has path covering number at least $9$. -/
@[category test, AMS 5]
theorem wowii248Counterexample_pathCoverNumber : 9 ≤ wowii248Counterexample.pathCoverNumber := by
  apply le_csInf
  · refine ⟨_, Finset.univ.image fun x => ({x} : Finset (Fin 16)), rfl, ?_, ?_, ?_⟩
    · intro s1 h1 s2 h2 hne
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h2
      simpa [Finset.disjoint_singleton] using hne
    · intro x _
      simp
    · intro s hs
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨x, x, .nil, Walk.IsPath.nil, by simp⟩
  · rintro k ⟨P, rfl, hP⟩
    exact wowii248Counterexample_card_le_of_isPathCover hP

/--
WOWII [Conjecture 248](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\mathrm{girth}(G) \ge 6$,
$$\gamma_t(G) \ge \sqrt{2 p(G)},$$
where $\gamma_t(G)$ is the total domination number and $p(G)$ is the path covering number (the
minimum number of vertex-disjoint paths that cover all vertices). Here $\mathrm{girth}(G)$ is the
length of a shortest cycle, and `SimpleGraph.girth` is $0$ for an acyclic graph, so trees are
excluded.

The claim is false. Let $G$ be the $6$-cycle with $10$ pendant vertices attached to one cycle
vertex $v$ (`wowii248Counterexample`), so $n = 16$ and $\mathrm{girth}(G) = 6$. Then
$\gamma_t(G) = 4$. Only one path of a cover passes through $v$, and it contains at most two
pendant vertices, so $p(G) \ge 9$ and $\sqrt{2 p(G)} \ge \sqrt{18} > 4$.
-/
@[category research solved, AMS 5]
theorem conjecture248 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      G.Connected → 6 ≤ G.girth →
      √(2 * (G.pathCoverNumber : ℝ)) ≤ G.totalDominationNumber := by
  intro h
  have h1 := h (Fin 16) wowii248Counterexample wowii248Counterexample_connected
    wowii248Counterexample_girth.ge
  have hp : (9 : ℝ) ≤ wowii248Counterexample.pathCoverNumber := by
    exact_mod_cast wowii248Counterexample_pathCoverNumber
  have hg : (wowii248Counterexample.totalDominationNumber : ℝ) ≤ 4 := by
    exact_mod_cast wowii248Counterexample_gt
  have h4 : (4 : ℝ) < √(2 * (wowii248Counterexample.pathCoverNumber : ℝ)) :=
    Real.lt_sqrt (by norm_num) |>.2 (by linarith)
  linarith

end WrittenOnTheWallII.GraphConjecture248
