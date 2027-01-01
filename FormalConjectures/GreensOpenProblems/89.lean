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
# Ben Green's Open Problem 89

*References:*
- [Gr26] Ben Green, [100 Open Problems, Problem 89](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.89).
- [GS16] Ben Green and Tom Sanders, [Fourier uniformity on subspaces](https://arxiv.org/abs/1510.08739).
- [CF13] David Conlon and Jacob Fox, [Graph removal lemmas](https://arxiv.org/abs/1211.3487),
  Lemma 3.6.
- [IW23] Siddharth Iyer and Michael Whitmeyer,
  [Searching for Regularity in Bounded Functions](https://arxiv.org/abs/2207.13312), Lemma 4.11.
-/

@[expose] public section

namespace Green89

variable {n : ℕ}

/-- The proportion of the points of the linear subspace $V$ that lie in $A$. -/
noncomputable def subspaceDensity (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) : ℝ :=
  ((V : Set (𝔽₂ n)) ∩ A).ncard / ((V : Set (𝔽₂ n)).ncard : ℝ)

/-- Restricting to any hyperplane of $V$ changes the density by at most $\varepsilon$. -/
def IsCodimOneStable (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) (ε : ℝ) : Prop :=
  ∀ W ≤ V, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V →
    |subspaceDensity A V - subspaceDensity A W| ≤ ε

/-- A codimension budget $B$ works in every ambient dimension $n>B$. -/
def IsCodimBound (ε B : ℝ) : Prop :=
  ∀ (n : ℕ), B < n → ∀ A : Set (𝔽₂ n), ∃ V : Submodule (ZMod 2) (𝔽₂ n),
    0 < Module.finrank (ZMod 2) V ∧
      ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤ B ∧ IsCodimOneStable A V ε

/-- The positive-dimensional formulation is equivalent to allowing the zero space in all
dimensions: its codimension is $n$, so it can discharge only the cases $n\le B$. -/
@[category API, AMS 5 11]
theorem isCodimBound_iff_all_dimensions (ε B : ℝ) :
    IsCodimBound ε B ↔ ∀ (n : ℕ) (A : Set (𝔽₂ n)), ∃ V : Submodule (ZMod 2) (𝔽₂ n),
      ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤ B ∧ IsCodimOneStable A V ε := by
  constructor
  · intro h n A
    by_cases hn : B < (n : ℝ)
    · obtain ⟨V, _, hV, hs⟩ := h n hn A
      exact ⟨V, hV, hs⟩
    · refine ⟨⊥, ?_, ?_⟩
      · simpa using le_of_not_gt hn
      · intro W _ hW
        simp at hW
  · intro h n hn A
    obtain ⟨V, hV, hs⟩ := h n A
    refine ⟨V, Nat.pos_of_ne_zero ?_, hV, hs⟩
    intro hzero
    have : (n : ℝ) ≤ B := by simpa [hzero] using hV
    exact this.not_gt hn

/-- Subspace densities lie in the closed unit interval. -/
@[category API, AMS 5 11]
theorem subspaceDensity_mem_Icc (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) :
    subspaceDensity A V ∈ Set.Icc 0 1 := by
  unfold subspaceDensity
  constructor
  · positivity
  · apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast Set.ncard_inter_le_ncard_left (V : Set (𝔽₂ n)) A

/-- The densities of a set and its complement on the same subspace sum to one. -/
@[category API, AMS 5 11]
theorem subspaceDensity_compl (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) :
    subspaceDensity Aᶜ V = 1 - subspaceDensity A V := by
  have hpos : 0 < ((V : Set (𝔽₂ n)).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (s := (V : Set (𝔽₂ n))) (Set.toFinite _)).2 ⟨0, V.zero_mem⟩
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (V : Set (𝔽₂ n)) A
  unfold subspaceDensity
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hpos.ne', one_mul, add_comm]
  exact_mod_cast h

/-- Complementing the set preserves stability at every tolerance. -/
@[category API, AMS 5 11]
theorem isCodimOneStable_compl_iff (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) (ε : ℝ) :
    IsCodimOneStable Aᶜ V ε ↔ IsCodimOneStable A V ε := by
  simp only [IsCodimOneStable, subspaceDensity_compl, sub_sub_sub_cancel_left,
    abs_sub_comm (subspaceDensity A _) (subspaceDensity A V)]

/-- Inside $V$, the density of a subspace $U \le V$ is the ratio of their orders. -/
@[category API, AMS 5 11]
theorem subspaceDensity_of_le {U V : Submodule (ZMod 2) (𝔽₂ n)} (h : U ≤ V) :
    subspaceDensity (U : Set (𝔽₂ n)) V =
      (2 : ℝ) ^ Module.finrank (ZMod 2) U / 2 ^ Module.finrank (ZMod 2) V := by
  have hc (W : Submodule (ZMod 2) (𝔽₂ n)) :
      (W : Set (𝔽₂ n)).ncard = 2 ^ Module.finrank (ZMod 2) W := by
    change Nat.card W = _
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  rw [subspaceDensity, Set.inter_eq_self_of_subset_right h, hc, hc]
  push_cast
  rfl

/-- In the binary plane the density of the origin changes by exactly $1/4$ on every line. -/
@[category test, AMS 5 11]
theorem origin_in_plane (W : Submodule (ZMod 2) (𝔽₂ 2)) (hline : Module.finrank (ZMod 2) W = 1) :
    let A : Set (𝔽₂ 2) := (⊥ : Submodule (ZMod 2) (𝔽₂ 2))
    |subspaceDensity A ⊤ - subspaceDensity A W| = 1 / 4 := by
  dsimp only
  have ht : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (𝔽₂ 2)) = 2 := by
    simp [𝔽₂, 𝔽]
  rw [subspaceDensity_of_le (bot_le : (⊥ : Submodule (ZMod 2) (𝔽₂ 2)) ≤ ⊤),
    subspaceDensity_of_le (bot_le : (⊥ : Submodule (ZMod 2) (𝔽₂ 2)) ≤ W), ht, hline]
  norm_num

/-- The first coordinate plane in the binary cube has maximum ambient fluctuation $1/2$. -/
@[category test, AMS 5 11]
theorem coordinate_plane_in_cube (ε : ℝ) :
    let H := LinearMap.ker (LinearMap.proj 0 : 𝔽₂ 3 →ₗ[ZMod 2] ZMod 2)
    IsCodimOneStable (H : Set (𝔽₂ 3)) ⊤ ε ↔ 1 / 2 ≤ ε := by
  let f : 𝔽₂ 3 →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 0
  change IsCodimOneStable (f.ker : Set (𝔽₂ 3)) ⊤ ε ↔ _
  have hf : f ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun g : 𝔽₂ 3 →ₗ[ZMod 2] ZMod 2 ↦
    g (fun _ ↦ 1)) h)
  have ht : Module.finrank (ZMod 2) (𝔽₂ 3) = 3 := by simp [𝔽₂, 𝔽]
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hr : Module.finrank (ZMod 2) f.ker = 2 := by omega
  have htop : subspaceDensity (f.ker : Set (𝔽₂ 3)) ⊤ = 1 / 2 := by
    norm_num [subspaceDensity_of_le (le_top : f.ker ≤ ⊤), finrank_top, ht, hr]
  constructor
  · intro hs
    have h := hs f.ker le_top (hk.trans (finrank_top _ _).symm)
    norm_num [htop, subspaceDensity_of_le (le_refl f.ker), hr] at h
    exact h
  · intro hε W _ _
    rw [htop, abs_le]
    have hb := subspaceDensity_mem_Icc (f.ker : Set (𝔽₂ 3)) W
    constructor <;> linarith [hb.1, hb.2]

/-- [Gr26, Problem 89] asks for moderately small codimension without prescribing a rate.
In the polynomial interpretation, do absolute constants $C,k>0$ suffice for a bound
$C(1/\varepsilon)^k$? We require a positive-dimensional witness whenever the ambient
dimension exceeds this budget. -/
@[category research open, question, AMS 5 11]
theorem green_89 :
    ∃ C > (0 : ℝ), ∃ k : ℕ, 0 < k ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsCodimBound ε (C * ε⁻¹ ^ k) := by
  sorry

/-- Manners' exponential upper bound, as reported in [Gr26, Problem 89]. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/MelQiao/lean-proofs/blob/ea0ab1ec82973075f0a8ec7293263f004931c799/Green89Exponential/Solution.lean#L355"]
theorem green_89.variants.exponential :
    ∃ C > (0 : ℝ), ∃ k : ℕ, 0 < k ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsCodimBound ε ((2 : ℝ) ^ (C * ε⁻¹ ^ k)) := by
  sorry

/-- For arbitrarily small $\varepsilon$, the strict majority set in an odd-dimensional
binary cube forces every stable linear subspace to have codimension at least $c/\varepsilon$.
This follows from [IW23, Lemma 4.11] for affine restrictions of the majority function. -/
@[category research solved, AMS 5 11]
theorem green_89.variants.majority_lower_bound :
    ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ n : ℕ, Odd n ∧
      ∀ V : Submodule (ZMod 2) (𝔽₂ n),
        IsCodimOneStable {x | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card} V ε →
          c / ε ≤ ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
  sorry

end Green89
