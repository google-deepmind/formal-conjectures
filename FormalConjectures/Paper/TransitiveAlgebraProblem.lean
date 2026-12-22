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
# Transitive Algebra Problem

The transitive algebra problem, posed by Richard Kadison (1955) and studied extensively by
William Arveson (1967), asks whether every weakly closed unital subalgebra of bounded linear
operators on a complex Hilbert space that has no non-trivial closed invariant subspaces must
be the algebra of all bounded linear operators.

*References:*
- R. V. Kadison, *On the orthogonalization of operator representations*, Amer. J. Math. **77**
  (1955), 600–620.
- W. B. Arveson, *A density theorem for operator algebras*, Duke Math. J. **34** (1967), 635–647.
- H. Radjavi and P. Rosenthal, *Invariant Subspaces*, 2nd ed., Dover (2003), Chapter 8.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TransitiveAlgebraProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A subalgebra `𝒜` of bounded linear operators on `H` is closed in the weak operator topology
(WOT) if its preimage under `ContinuousLinearMapWOT.toCLM` is closed in `H →WOT[ℂ] H`. -/
def IsWOTClosed (𝒜 : Subalgebra ℂ (H →L[ℂ] H)) : Prop :=
  IsClosed (ContinuousLinearMapWOT.toCLM ⁻¹' (𝒜 : Set (H →L[ℂ] H)))

/-- A subalgebra `𝒜` of bounded linear operators on `H` is transitive if the only closed linear
subspaces of `H` invariant under every operator in `𝒜` are `⊥` and `⊤`. -/
def IsTransitive (𝒜 : Subalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
    (∀ T ∈ 𝒜, W.map T.toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤

/--
**The Transitive Algebra Problem** (Kadison 1955, Arveson 1967):

Every WOT-closed unital subalgebra `𝒜` of `B(H)` on a separable complex Hilbert space `H`
that is transitive (has no non-trivial closed invariant subspaces) must equal `B(H)`.

For finite-dimensional `H` this is Burnside's theorem; for infinite-dimensional separable
Hilbert spaces the problem remains open.
-/
@[category research open, AMS 47]
theorem transitive_algebra_problem [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (𝒜 : Subalgebra ℂ (H →L[ℂ] H))
    (hclosed : IsWOTClosed 𝒜) (htrans : IsTransitive 𝒜) :
    𝒜 = ⊤ := by
  sorry

/-- The full operator algebra `B(H)` is closed in the weak operator topology. -/
@[category test, AMS 47]
theorem isWOTClosed_top : IsWOTClosed (⊤ : Subalgebra ℂ (H →L[ℂ] H)) := by
  simp [IsWOTClosed]

/-- The full operator algebra `B(H)` is transitive on any complex inner product space `H`. -/
@[category test, AMS 47]
theorem isTransitive_top : IsTransitive (⊤ : Subalgebra ℂ (H →L[ℂ] H)) := by
  intro W _ hinv
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    rw [eq_top_iff]
    intro w _
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hW (le_antisymm (fun x hx => by simp [h x hx]) bot_le)
    have hnorm : (‖v‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hv0)
    let f : H →L[ℂ] ℂ := innerSL ℂ v
    let T : H →L[ℂ] H := (((‖v‖ : ℂ) ^ 2)⁻¹ • f).smulRight w
    have hTv : T v = w := by
      simp only [T, f, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
        Pi.smul_apply, innerSL_apply_apply, inner_self_eq_norm_sq_to_K,
        Complex.coe_algebraMap, smul_eq_mul, inv_mul_cancel₀ hnorm, one_smul]
    have hmem : T v ∈ W := hinv T trivial ⟨v, hvW, rfl⟩
    rwa [hTv] at hmem

/-- On a subsingleton space, every subalgebra of `B(H)` equals `⊤`. -/
@[category test, AMS 47]
theorem transitive_algebra_of_subsingleton [Subsingleton H]
    (𝒜 : Subalgebra ℂ (H →L[ℂ] H)) : 𝒜 = ⊤ := by
  ext T
  simp only [Algebra.mem_top, iff_true]
  have hT : T = 0 := Subsingleton.elim T 0
  rw [hT]
  exact 𝒜.zero_mem

/-- On a 1-dimensional complex inner product space, every unital subalgebra of `B(H)`
equals `⊤`. -/
@[category test, AMS 47]
theorem transitive_algebra_of_finrank_eq_one [FiniteDimensional ℂ H]
    (h1 : Module.finrank ℂ H = 1) (𝒜 : Subalgebra ℂ (H →L[ℂ] H)) : 𝒜 = ⊤ := by
  ext T
  simp only [Algebra.mem_top, iff_true]
  have hnt : Nontrivial H := by
    rw [← Module.finrank_pos_iff (R := ℂ)]
    omega
  obtain ⟨v, hv0⟩ := exists_ne (0 : H)
  have hspan : Submodule.span ℂ {v} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv0, h1]
  have hmem : T v ∈ Submodule.span ℂ {v} := by rw [hspan]; trivial
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hT : T = algebraMap ℂ (H →L[ℂ] H) c := by
    ext x
    have hx : x ∈ Submodule.span ℂ {v} := by rw [hspan]; trivial
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    calc T (a • v) = a • T v := map_smul T a v
      _ = a • (c • v) := by rw [hc]
      _ = c • (a • v) := smul_comm a c v
      _ = (algebraMap ℂ (H →L[ℂ] H) c) (a • v) := by
            rw [Algebra.algebraMap_eq_smul_one]; rfl
  rw [hT]
  exact 𝒜.algebraMap_mem c

/-- The scalar subalgebra `⊥` is not transitive when `dim H ≥ 2`. -/
@[category test, AMS 47]
theorem not_isTransitive_bot_of_two_le_rank (hdim : 2 ≤ Module.rank ℂ H) :
    ¬ IsTransitive (⊥ : Subalgebra ℂ (H →L[ℂ] H)) := by
  intro htrans
  have hnt : Nontrivial H := by
    rw [← rank_pos_iff_nontrivial (R := ℂ)]
    exact lt_of_lt_of_le (by norm_num) hdim
  obtain ⟨v, hv0⟩ := exists_ne (0 : H)
  let W : Submodule ℂ H := Submodule.span ℂ {v}
  have hclosed : IsClosed (W : Set H) := Submodule.isClosed_of_finiteDimensional W
  have hinv : ∀ T ∈ (⊥ : Subalgebra ℂ (H →L[ℂ] H)), W.map T.toLinearMap ≤ W := by
    intro T hT
    rw [Algebra.mem_bot] at hT
    obtain ⟨c, rfl⟩ := hT
    rintro _ ⟨x, hx, rfl⟩
    change c • x ∈ W
    exact W.smul_mem c hx
  rcases htrans W hclosed hinv with hbot | htop
  · exact hv0 ((Submodule.span_singleton_eq_bot (R := ℂ)).mp hbot)
  · have hrankW : Module.rank ℂ W ≤ 1 := by
      simpa using rank_span_le (R := ℂ) ({v} : Set H)
    have hrankH : Module.rank ℂ H ≤ 1 := by
      rw [← rank_top ℂ H, ← htop]
      exact hrankW
    have hle : (2 : Cardinal) ≤ 1 := le_trans hdim hrankH
    norm_num at hle

end TransitiveAlgebraProblem
