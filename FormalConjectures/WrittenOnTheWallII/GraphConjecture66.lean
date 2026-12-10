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
# Written on the Wall II - Conjecture 66

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
- [D. Bhattacharjee, A counterexample to a conjecture of Graffiti.pc on the forest number](https://hexagonmath.org/pdf/2610.00501v1)

The conjecture bounds the forest number $f(G)$ of a connected graph from below by
$2\lceil \mathrm{em}(\overline G)/\deg_{\mathrm{avg}}(G)\rceil$, where $\mathrm{em}$ is the
even mode. Its definition admits two readings: the smallest even degree among the even
degrees of greatest frequency, or the smallest even degree among the degrees of greatest
frequency overall. The ceiling in the statement may also have been meant as a floor.
All four combinations are false.

Bhattacharjee refutes them with chains of $K_4$'s (56 vertices for all four readings).
The counterexample formalized here is smaller: twelve disjoint triangles and a hub joined by
one edge to one vertex of each triangle. It has $37$ vertices and $48$ edges, and its forest
number is $25$ (at most two vertices of each triangle, plus the hub). Its complement has
the even degree $34$ as the unique most frequent degree, and
$34\cdot 37/96$ gives right-hand sides $28$ (ceiling) and $26$ (floor), both above $25$.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture66

open SimpleGraph Finset

/-- The number of vertices of `H` of degree `d`. -/
def freq {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ) : ℕ :=
  #{v | H.degree v = d}

/-- `d` is the even mode of `H` in the first reading: the smallest most frequent
degree among the even degrees that occur. -/
def IsEvenMode {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ) : Prop :=
  0 < freq H d ∧ Even d ∧
    ∀ k, 0 < freq H k → Even k → freq H k ≤ freq H d ∧ (freq H k = freq H d → d ≤ k)

/-- `d` is the even mode of `H` in the second reading: the smallest even degree among the
degrees of greatest frequency overall. -/
def IsEvenModeGlobal {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) : Prop :=
  0 < freq H d ∧ Even d ∧
    ∀ k, 0 < freq H k → freq H k ≤ freq H d ∧ (Even k → freq H k = freq H d → d ≤ k)

/-- The conjectured bound at degree `d`, as a real number:
$d / \deg_{\mathrm{avg}}(G)$ with $\deg_{\mathrm{avg}}(G)=2|E|/|V|$. -/
noncomputable def ratio {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (d : ℕ) : ℝ :=
  (d : ℝ) / ((2 * #G.edgeFinset : ℕ) / (Fintype.card α : ℝ))

namespace Counterexample

/-- Vertices `3i, 3i+1, 3i+2` form the triangle `i` for `i < 12`; vertex `36` is the hub,
joined to `3i` for each `i`. -/
abbrev graph : SimpleGraph (Fin 37) :=
  SimpleGraph.fromRel fun x y =>
    (x.val < 36 ∧ y.val < 36 ∧ x.val / 3 = y.val / 3) ∨ (x.val = 36 ∧ y.val % 3 = 0 ∧ y.val < 36)


@[category API, AMS 5]
lemma adj_iff (x y : Fin 37) : graph.Adj x y ↔ x ≠ y ∧
    ((x.val < 36 ∧ y.val < 36 ∧ x.val / 3 = y.val / 3) ∨ (x.val = 36 ∧ y.val % 3 = 0 ∧ y.val < 36) ∨
      (y.val < 36 ∧ x.val < 36 ∧ y.val / 3 = x.val / 3) ∨ (y.val = 36 ∧ x.val % 3 = 0 ∧ x.val < 36)) := by
  simp only [SimpleGraph.fromRel_adj]
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, ?_⟩ <;> tauto

/-- The counterexample is connected: every vertex is a hub neighbour or adjacent to one. -/
@[category API, AMS 5]
lemma connected : graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable graph).mpr
  refine ⟨36, fun x => ?_⟩
  by_cases hx : x = 36
  · rw [hx]
  have hxlt : x.val < 36 := by
    have hne : x.val ≠ 36 := fun h => hx (Fin.ext h)
    have := x.isLt
    omega
  let p : Fin 37 := ⟨3 * (x.val / 3), by omega⟩
  have hHub : graph.Adj 36 p := by
    rw [adj_iff]
    refine ⟨fun h => ?_, Or.inr (Or.inl ⟨rfl, by simp [p], by simp [p]; omega⟩)⟩
    have he : 36 = p.val := congrArg Fin.val h
    simp [p] at he
    omega
  by_cases he : p = x
  · exact he ▸ hHub.reachable
  · have hpx : graph.Adj p x := by
      rw [adj_iff]
      exact ⟨he, Or.inl ⟨by simp [p]; omega, hxlt, by simp [p]⟩⟩
    exact hHub.reachable.trans hpx.reachable

private def block (x : Fin 37) : Fin 13 := ⟨x.val / 3, by have := x.isLt; omega⟩

private def cap (i : Fin 13) : ℕ := if i.val = 12 then 1 else 2

@[category API, AMS 5]
private lemma block_card_le (F : Finset (Fin 37))
    (hF : (graph.induce (F : Set (Fin 37))).IsAcyclic) (i : Fin 13) :
    #{x ∈ F | block x = i} ≤ cap i := by
  by_cases hi : i.val = 12
  · rw [cap, if_pos hi]
    have hsub : {x ∈ F | block x = i} ⊆ {(36 : Fin 37)} := by
      intro x hx
      have h := congrArg Fin.val (Finset.mem_filter.mp hx).2
      change x.val / 3 = i.val at h
      have hl := x.isLt
      exact Finset.mem_singleton.mpr (Fin.ext (show x.val = 36 by omega))
    simpa using Finset.card_le_card hsub
  · rw [cap, if_neg hi]
    by_contra! hToo
    obtain ⟨T, hTB, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ #{x ∈ F | block x = i} by omega)
    have hTF : T ⊆ F := hTB.trans (Finset.filter_subset _ _)
    let e : (↑T : Type) ↪ (F : Set (Fin 37)) :=
      ⟨fun x => ⟨x.val, hTF x.property⟩,
        fun _ _ he => Subtype.ext (congrArg (fun z : (F : Set (Fin 37)) => z.val) he)⟩
    apply hF.cliqueFree (by decide : 3 ≤ 3) (T.attach.map e)
    rw [SimpleGraph.isNClique_induce_iff, Finset.map_map]
    change graph.IsNClique 3 (T.attach.map (Function.Embedding.subtype _))
    rw [Finset.attach_map_val]
    refine ⟨?_, hT⟩
    intro x hx y hy hne
    have hxi := congrArg Fin.val (Finset.mem_filter.mp (hTB hx)).2
    have hyi := congrArg Fin.val (Finset.mem_filter.mp (hTB hy)).2
    change x.val / 3 = i.val at hxi
    change y.val / 3 = i.val at hyi
    have hxlt := x.isLt
    have hylt := y.isLt
    rw [adj_iff]
    exact ⟨hne, Or.inl ⟨by omega, by omega, hxi.trans hyi.symm⟩⟩

/-- An induced forest has at most two vertices in each triangle and one hub vertex. -/
@[category API, AMS 5]
lemma forest_card_le (F : Finset (Fin 37))
    (hF : (graph.induce (F : Set (Fin 37))).IsAcyclic) : #F ≤ 25 := by
  have hSum : #F = ∑ i : Fin 13, #{x ∈ F | block x = i} :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (block x))
  rw [hSum]
  calc
    _ ≤ ∑ i : Fin 13, cap i := Finset.sum_le_sum fun i _ => block_card_le F hF i
    _ = 25 := by decide +kernel

/-- The non-port triangle vertices and the hub induce a forest on `25` vertices. -/
@[category API, AMS 5]
lemma forest_exists :
    ∃ F : Finset (Fin 37), (graph.induce (F : Set (Fin 37))).IsAcyclic ∧ #F = 25 := by
  let F : Finset (Fin 37) := Finset.univ.filter (fun x => x.val % 3 ≠ 0 ∨ x.val = 36)
  let J := graph.induce (F : Set (Fin 37))
  refine ⟨F, ?_, by decide +kernel⟩
  intro x p hp
  have hKeep (v : (F : Set (Fin 37))) : v.val.val % 3 ≠ 0 ∨ v.val.val = 36 :=
    (Finset.mem_filter.mp v.property).2
  have hSub : (J.neighborSet x).Subsingleton := by
    intro y hy z hz
    have hy1 : graph.Adj x.val y.val := hy
    have hz1 : graph.Adj x.val z.val := hz
    rw [adj_iff] at hy1 hz1
    have hxy : x.val.val ≠ y.val.val := fun h => hy1.1 (Fin.ext h)
    have hxz : x.val.val ≠ z.val.val := fun h => hz1.1 (Fin.ext h)
    have hx := hKeep x
    have hy' := hKeep y
    have hz' := hKeep z
    have hyl := y.val.isLt
    have hzl := z.val.isLt
    apply Subtype.ext
    apply Fin.ext
    omega
  have hTwo := hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support
  have hLe := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset x)
  change _ ≤ (J.neighborSet x).ncard at hLe
  have hOne := Set.ncard_le_one_iff_subsingleton.mpr hSub
  omega

/-- The forest number of the counterexample is `25`. -/
@[category API, AMS 5]
lemma forest_number : graph.largestInducedForestSize = 25 := by
  obtain ⟨F, hF, hc⟩ := forest_exists
  unfold largestInducedForestSize
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨25, F, hF, hc⟩
    rintro n ⟨s, hs, rfl⟩
    exact forest_card_le s hs
  · exact le_csSup ⟨25, by rintro n ⟨s, hs, rfl⟩; exact forest_card_le s hs⟩ ⟨F, hF, hc⟩

instance : DecidableRel graphᶜ.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ¬ graph.Adj a b))

/-- The counterexample has `48` edges. -/
@[category API, AMS 5]
lemma edges : #graph.edgeFinset = 48 := by decide +kernel

/-- In the complement the degrees are `34` (24 times), `33` (12 times) and `24` (once). -/
@[category API, AMS 5]
lemma compl_freq : freq graphᶜ 34 = 24 ∧ freq graphᶜ 33 = 12 ∧ freq graphᶜ 24 = 1 ∧
    ∀ x : Fin 37, graphᶜ.degree x = 34 ∨ graphᶜ.degree x = 33 ∨ graphᶜ.degree x = 24 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `34` is the even mode of the complement in the second (global) reading, hence in the first. -/
@[category API, AMS 5]
lemma mode_global : IsEvenModeGlobal graphᶜ 34 := by
  obtain ⟨h34, h33, h24, hv⟩ := compl_freq
  refine ⟨by omega, by decide, ?_⟩
  intro k hk
  by_cases k34 : k = 34
  · subst k34; exact ⟨le_rfl, fun _ _ => le_rfl⟩
  by_cases k33 : k = 33
  · subst k33; rw [h33, h34]; exact ⟨by omega, fun _ _ => by omega⟩
  by_cases k24 : k = 24
  · subst k24; rw [h24, h34]; exact ⟨by omega, fun _ _ => by omega⟩
  exfalso
  have : freq graphᶜ k = 0 := by
    unfold freq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rcases hv x with h | h | h <;> omega
  omega

@[category API, AMS 5]
lemma mode : IsEvenMode graphᶜ 34 := by
  obtain ⟨h0, he, h⟩ := mode_global
  exact ⟨h0, he, fun k hk heven => ⟨(h k hk).1, (h k hk).2 heven⟩⟩

/-- The ratio `em / degavg` equals `629/48`, between `13` and `14`. -/
@[category API, AMS 5]
lemma ratio_value : ratio graph 34 = 629 / 48 := by
  unfold ratio
  rw [edges]
  simp only [Fintype.card_fin]
  norm_num

end Counterexample

open Counterexample
/-- Graffiti.pc Conjecture 66 as printed (ceiling, first reading of the even mode) is false. -/
@[category research solved, AMS 5]
theorem conjecture66 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  intro h
  have := h (Fin 37) graph connected 34 mode
  rw [forest_number, ratio_value] at this
  have h14 : ⌈(629 / 48 : ℝ)⌉ = 14 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [h14] at this
  omega

/-- The ceiling version with the second reading of the even mode is false. -/
@[category research solved, AMS 5]
theorem conjecture66_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  intro h
  have := h (Fin 37) graph connected 34 mode_global
  rw [forest_number, ratio_value] at this
  have h14 : ⌈(629 / 48 : ℝ)⌉ = 14 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [h14] at this
  omega

/-- The floor version with the first reading of the even mode is false. -/
@[category research solved, AMS 5]
theorem conjecture66_floor :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) := by
  intro h
  have := h (Fin 37) graph connected 34 mode
  rw [forest_number, ratio_value] at this
  have h13 : ⌊(629 / 48 : ℝ)⌋ = 13 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [h13] at this
  omega

/-- The floor version with the second reading of the even mode is false. All four readings
fail simultaneously at the 37-vertex graph above. -/
@[category research solved, AMS 5]
theorem conjecture66_floor_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) := by
  intro h
  have := h (Fin 37) graph connected 34 mode_global
  rw [forest_number, ratio_value] at this
  have h13 : ⌊(629 / 48 : ℝ)⌋ = 13 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [h13] at this
  omega

end WrittenOnTheWallII.GraphConjecture66
