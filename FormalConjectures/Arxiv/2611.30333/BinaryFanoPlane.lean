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
# The binary analogue of the Fano plane

Can one choose three-dimensional subspaces of $\mathbb F_2^7$ so that each two-dimensional
subspace lies in exactly one of them? This is the existence question for a binary
$2$-$(7,3,1)_2$ subspace design.

*Reference:* S. Kurz, *Alpha-points of a putative binary q-analog of the Fano plane*,
[Section 1](https://arxiv.org/abs/2611.30333).
-/

@[expose] public section

namespace Arxiv.«2611.30333»

/-- In an $S_2(2,3,n)$, the blocks are three-dimensional and cover each two-dimensional
subspace exactly once. -/
def IsBinarySteinerSystem (n : ℕ) (D : Set (Submodule (ZMod 2) (Fin n → ZMod 2))) : Prop :=
  (∀ B ∈ D, Module.finrank (ZMod 2) B = 3) ∧
  ∀ L : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) L = 2 →
    ∃! B ∈ D, L ≤ B

/-- Two blocks containing a common two-dimensional subspace must coincide. -/
@[category API, AMS 5 51]
theorem IsBinarySteinerSystem.eq_of_common_line {n : ℕ}
    {D : Set (Submodule (ZMod 2) (Fin n → ZMod 2))} (h : IsBinarySteinerSystem n D)
    {L B C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hl : Module.finrank (ZMod 2) L = 2)
    (hb : B ∈ D) (hc : C ∈ D) (hlb : L ≤ B) (hlc : L ≤ C) : B = C :=
  (h.2 L hl).unique ⟨hb, hlb⟩ ⟨hc, hlc⟩

/-- A binary Fano plane would have $381$ blocks (Kurz, §1). Count ordered pairs of
distinct nonzero vectors. Each pair spans a line, so it occurs in exactly one block. -/
@[category API, AMS 5 51]
theorem IsBinarySteinerSystem.card_blocks
    {D : Set (Submodule (ZMod 2) (Fin 7 → ZMod 2))} (h : IsBinarySteinerSystem 7 D) :
    D.ncard = 381 := by
  classical
  let V := Fin 7 → ZMod 2
  let pairs (B : Submodule (ZMod 2) V) := ((B : Set V).toFinset.erase 0).offDiag
  have mem (B : Submodule (ZMod 2) V) (x y : V) :
      (x, y) ∈ pairs B ↔ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x ∈ B ∧ y ∈ B := by
    simp only [pairs, Finset.mem_offDiag, Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe]
    tauto
  have count (B : Submodule (ZMod 2) V) {d : ℕ} (hd : Module.finrank (ZMod 2) B = d) :
      (pairs B).card = (2 ^ d - 1) * (2 ^ d - 1) - (2 ^ d - 1) := by
    have size : Fintype.card (B : Set V) = 2 ^ d := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, ← hd]
      rfl
    unfold pairs
    rw [Finset.offDiag_card, Finset.card_erase_of_mem (by simp), Set.toFinset_card, size]
  have unique (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
      ∃! B ∈ D, x ∈ B ∧ y ∈ B := by
    have hi : LinearIndependent (ZMod 2) ![x, y] := by
      refine linearIndependent_fin2.mpr ⟨hy, fun a => ?_⟩
      change a • y ≠ x
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
      · rwa [zero_smul, ne_comm]
      · rwa [one_smul, ne_comm]
    simpa only [Matrix.range_cons_cons_empty, Submodule.span_le, Set.insert_subset_iff,
      Set.singleton_subset_iff, SetLike.mem_coe] using
      h.2 _ ((finrank_span_eq_card hi).trans (Fintype.card_fin 2))
  have cover : D.toFinset.biUnion pairs = pairs ⊤ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Set.mem_toFinset, mem, Submodule.mem_top, and_true]
    exact ⟨fun ⟨_, _, hx, hy, hne, _⟩ => ⟨hx, hy, hne⟩, fun ⟨hx, hy, hne⟩ => by
      obtain ⟨B, hB, hxy⟩ := (unique x y hx hy hne).exists
      exact ⟨B, hB, hx, hy, hne, hxy⟩⟩
  have disj : (D.toFinset : Set _).PairwiseDisjoint pairs := by
    rw [Set.coe_toFinset]
    intro B hB C hC hne
    apply Finset.disjoint_left.mpr
    rintro ⟨x, y⟩ hb hc
    obtain ⟨hx, hy, hxy, hb'⟩ := (mem B x y).mp hb
    obtain ⟨_, _, _, hc'⟩ := (mem C x y).mp hc
    exact hne ((unique x y hx hy hxy).unique ⟨hB, hb'⟩ ⟨hC, hc'⟩)
  have total := Finset.card_biUnion disj
  have dim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) V) = 7 := by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
  rw [cover, count ⊤ dim,
    Finset.sum_congr rfl (g := fun _ => 42) (fun B hB => by
      rw [count B (h.1 B (Set.mem_toFinset.mp hB))]
      decide), Finset.sum_const, smul_eq_mul] at total
  rw [Set.ncard_eq_toFinset_card']
  omega

/-- In dimension three the whole space is the only block needed. -/
@[category test, AMS 5 51]
theorem single_block : IsBinarySteinerSystem 3 {⊤} := by
  constructor
  · intro B hB
    rw [Set.mem_singleton_iff.mp hB, finrank_top, Module.finrank_pi, Fintype.card_fin]
  · intro L _
    exact ⟨⊤, ⟨rfl, le_top⟩, fun _ h => h.1⟩

/-- In dimension two the empty family fails to cover the whole space. -/
@[category test, AMS 5 51]
theorem empty_family : ¬ IsBinarySteinerSystem 2 ∅ := by
  intro h
  obtain ⟨B, ⟨hB, _⟩, _⟩ := h.2 ⊤ (by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin])
  exact hB

/-- In dimension seven the whole space cannot itself be a block. -/
@[category test, AMS 5 51]
theorem ambient_space : ¬ IsBinarySteinerSystem 7 {⊤} := by
  intro h
  have hd := h.1 ⊤ rfl
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hd
  exact (by decide : (7 : ℕ) ≠ 3) hd

/-- Does the binary analogue of the Fano plane, an $S_2(2,3,7)$, exist? -/
@[category research open, question, AMS 5 51]
theorem binary_fano_plane : ∃ D, IsBinarySteinerSystem 7 D := by
  sorry

end Arxiv.«2611.30333»
