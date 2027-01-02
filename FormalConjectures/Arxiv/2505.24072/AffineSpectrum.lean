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
# The Kovács–Nagy density conjecture for binary affine flats

* B. Kovács, Code-based [3,1]-avoiders in finite affine spaces AG(n,2),
  [arXiv:2505.24072](https://arxiv.org/abs/2505.24072),
  Conjecture 1.1, attributed there to Kovács and Nagy.
-/

@[expose] public section

namespace Arxiv.«2505.24072»

open Filter Topology

open scoped Classical in
/-- Every set of size `m` meets some translate of a `k`-dimensional subspace in exactly
`t` points. The translate may depend on the set. -/
def ForcesFlat (n k t m : ℕ) : Prop :=
  ∀ S : Finset (Fin n → ZMod 2), S.card = m →
    ∃ (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
      Module.finrank (ZMod 2) W = k ∧ (S.filter fun x => x - a ∈ W).card = t

open scoped Classical in
/-- The spectrum consists of the forcing sizes, including both endpoints when applicable. -/
noncomputable def flatSpectrum (n k t : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n + 1)).filter (ForcesFlat n k t)

/-- The empty set cannot force a positive intersection size. -/
@[category test, AMS 5 51]
theorem zero_notMem_flatSpectrum (n k t : ℕ) (ht : 0 < t) :
    0 ∉ flatSpectrum n k t := by
  classical
  intro h
  obtain ⟨W, a, _, hcard⟩ := (Finset.mem_filter.mp h).2 ∅ rfl
  simp only [Finset.filter_empty, Finset.card_empty] at hcard
  exact ht.ne' hcard.symm

/-- The whole space witnesses the intersection size for any set of that size. -/
@[category test, AMS 5 51]
theorem full_rank_mem_flatSpectrum (n t : ℕ) (ht : t ≤ 2 ^ n) :
    t ∈ flatSpectrum n n t := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), ?_⟩
  intro S hS
  refine ⟨⊤, 0, ?_, ?_⟩
  · simp [Module.finrank_fintype_fun_eq_card]
  · simp [hS]

/-- Kovács and Nagy conjecture that for fixed `k` and `t`, almost all sizes force a
`k`-flat with exactly `t` points of the set. The source divides by `2 ^ n` even though
there are `2 ^ n + 1` possible sizes. -/
@[category research open, AMS 5 51]
theorem affine_spectrum_density (k t : ℕ) (hk : 1 ≤ k) (ht : t ≤ 2 ^ k) :
    Tendsto (fun n : ℕ => ((flatSpectrum n k t).card : ℝ) / 2 ^ n) atTop (𝓝 1) := by
  sorry

end Arxiv.«2505.24072»
