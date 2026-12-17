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
