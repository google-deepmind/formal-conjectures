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
# Commensurated subgroups of free groups

Kourovka Notebook Problem 20.19 asks whether a non-abelian free group can contain two infinite
commensurated subgroups with trivial intersection. A subgroup $H$ of a group $G$ is
commensurated if $|H : H \cap gHg^{-1}|$ is finite for every $g \in G$. The notebook also asks
the same question for non-elementary hyperbolic groups. This file formalizes the free-group
question only.

The notebook records that the answer is negative if one of the two subgroups is normal. An
infinite finitely generated commensurated subgroup of a non-abelian free group of finite rank
has finite index, so two such subgroups cannot intersect trivially. The general question, which
allows infinitely generated subgroups, was open until Nilradical's affirmative solution. The December 2026 Kourovka Notebook lists
Problem 20.19 with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.19.
- [BEL+26] Y. Barnea, M. Ershov, A. Le Boudec, C. Reid, M. Vannacci and T. Weigel,
  *On commensurators of free groups and free pro-$p$ groups*, 2026. arXiv:2507.04120.
-/

@[expose] public section

namespace CommensuratedSubgroupsFreeGroups

/-- The conjugate subgroup $gHg^{-1}$. -/
def conjugate {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g : G →* G)

/--
A subgroup $H$ of $G$ is commensurated if $H \cap gHg^{-1}$ has finite index in $H$ for every
$g \in G$. Mathlib records an infinite index as $0$, so the relative index is required to be
nonzero.
-/
def IsCommensurated {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, (conjugate g H).relIndex H ≠ 0

/-- The whole group is a commensurated subgroup. -/
@[category test, AMS 20]
theorem isCommensurated_top (G : Type*) [Group G] : IsCommensurated (⊤ : Subgroup G) := by
  intro g
  have htop : conjugate g (⊤ : Subgroup G) = ⊤ := by
    ext x
    simp [conjugate]
  simp [htop, Subgroup.relIndex_self]

/-- The trivial subgroup is commensurated. -/
@[category test, AMS 20]
theorem isCommensurated_bot (G : Type*) [Group G] : IsCommensurated (⊥ : Subgroup G) := by
  intro g
  have hbot : conjugate g (⊥ : Subgroup G) = ⊥ := by
    simp [conjugate]
  simp [hbot, Subgroup.relIndex_self]

/-- Every normal subgroup is commensurated. -/
@[category test, AMS 20]
theorem isCommensurated_of_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    IsCommensurated H := by
  intro g
  have hconj : conjugate g H = H := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ‹H.Normal›.conj_mem y hy g
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
      simpa using ‹H.Normal›.conj_mem x hx g⁻¹
  simp [hconj, Subgroup.relIndex_self]

/-- Every finite-index subgroup is commensurated. -/
@[category test, AMS 20]
theorem isCommensurated_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    (hH : H.FiniteIndex) : IsCommensurated H := by
  intro g
  have hconj : (conjugate g H).FiniteIndex := ⟨by
    rw [conjugate, Subgroup.index_map_equiv]
    exact hH.index_ne_zero⟩
  rw [Subgroup.relIndex]
  exact Subgroup.index_ne_zero

/-- The first two generators of the free group of rank $2$ do not commute. -/
@[category test, AMS 20]
theorem freeRankTwo_generators_not_commute :
    FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0 := by
  intro h
  let ρ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i : Fin 2 =>
      if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hρ := congrArg ρ h
  simp [ρ] at hρ
  exact absurd hρ (by decide)

/--
Kourovka Notebook Problem 20.19, free-group case. Can a non-abelian free group contain two
infinite commensurated subgroups with trivial intersection?

Solved affirmatively by Nilradical, [Kourovka 20.19](https://nilradical.ai/results/kourovka-20-19/).
-/
@[category research solved, question, AMS 20]
theorem kourovka_20_19 :
    ∃ (α : Type) (_ : 2 ≤ Cardinal.mk α) (A B : Subgroup (FreeGroup α)),
      Infinite A ∧ Infinite B ∧ IsCommensurated A ∧ IsCommensurated B ∧ A ⊓ B = ⊥ := by
  sorry

end CommensuratedSubgroupsFreeGroups
