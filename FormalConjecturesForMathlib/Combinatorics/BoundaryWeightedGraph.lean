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

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Sym.Sym2

/-!
# Boundary-weighted graphs and cut entropy

Finite undirected graphs with nonnegative edge weights and colored boundary vertices model
static holographic entropy vectors. A subset of the colors determines the boundary condition
for a minimum cut.

* N. Bao et al., [The holographic entropy cone](https://arxiv.org/abs/1505.07839),
  Definition 2 and Theorem 5.
-/

@[expose] public section

open scoped BigOperators Finset NNReal

/-- An undirected weighted graph on vertices of type `V` with boundary colors of type `ι`.
A zero weight represents an absent edge. Loop weights are immaterial for cuts.
A vertex with no boundary color is an interior vertex. Colors may repeat or be absent. -/
structure BoundaryWeightedGraph (V ι : Type*) where
  weight : Sym2 V → ℝ≥0
  boundary : V → Option ι

namespace BoundaryWeightedGraph

variable {V ι : Type*} (G : BoundaryWeightedGraph V ι)

/-- A vertex set `W` is a cut for the color set `A` if each boundary vertex of a color in
`A` lies in `W` and every other boundary vertex lies outside `W`. -/
def IsCut (A : Finset ι) (W : Finset V) : Prop :=
  ∀ v p, G.boundary v = some p → (v ∈ W ↔ p ∈ A)

variable [Fintype V]

/-- The finite set of admissible cuts for a given subset of boundary colors. -/
noncomputable def cuts (A : Finset ι) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (G.IsCut A)

@[simp]
theorem mem_cuts {A : Finset ι} {W : Finset V} :
    W ∈ G.cuts A ↔ G.IsCut A W := by
  classical
  simp [cuts]

theorem cuts_nonempty (A : Finset ι) : (G.cuts A).Nonempty := by
  classical
  refine ⟨Finset.univ.filter (fun v ↦ ∃ p ∈ A, G.boundary v = some p), ?_⟩
  rw [mem_cuts]
  intro v p hp
  simp [hp]

variable [DecidableEq V]

/-- The total weight of the edges crossing from `W` to its complement.
Each crossing edge contributes exactly once. -/
noncomputable def cutWeight (W : Finset V) : ℝ :=
  ∑ v ∈ W, ∑ u ∈ Wᶜ, (G.weight s(v, u) : ℝ)

theorem cutWeight_nonneg (W : Finset V) : 0 ≤ G.cutWeight W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

@[simp]
theorem cutWeight_empty : G.cutWeight ∅ = 0 := by
  simp [cutWeight]

@[simp]
theorem cutWeight_univ : G.cutWeight Finset.univ = 0 := by
  simp [cutWeight]

@[simp]
theorem cutWeight_compl (W : Finset V) : G.cutWeight Wᶜ = G.cutWeight W := by
  simp only [cutWeight, compl_compl]
  rw [Finset.sum_comm]
  simp only [Sym2.eq_swap]

/-- The entropy of a subset of boundary colors is the minimum weight of an admissible cut. -/
noncomputable def entropy (A : Finset ι) : ℝ :=
  (G.cuts A).inf' (G.cuts_nonempty A) G.cutWeight

theorem entropy_nonneg (A : Finset ι) : 0 ≤ G.entropy A := by
  exact Finset.le_inf' _ _ fun W _ ↦ G.cutWeight_nonneg W

theorem entropy_le_cutWeight {A : Finset ι} {W : Finset V} (hW : G.IsCut A W) :
    G.entropy A ≤ G.cutWeight W :=
  Finset.inf'_le _ (G.mem_cuts.mpr hW)

theorem exists_min_cut (A : Finset ι) :
    ∃ W, G.IsCut A W ∧ G.entropy A = G.cutWeight W := by
  obtain ⟨W, hW, he⟩ := Finset.exists_mem_eq_inf' (G.cuts_nonempty A) G.cutWeight
  exact ⟨W, G.mem_cuts.mp hW, he⟩

@[simp]
theorem entropy_empty : G.entropy ∅ = 0 := by
  apply le_antisymm _ (G.entropy_nonneg ∅)
  simpa using G.entropy_le_cutWeight (A := ∅) (W := ∅) (by simp [IsCut])

section

variable [Fintype ι] [DecidableEq ι]

theorem IsCut.compl {A : Finset ι} {W : Finset V} (hW : G.IsCut A W) :
    G.IsCut Aᶜ Wᶜ := by
  intro v p hp
  simpa using not_congr (hW v p hp)

@[simp]
theorem entropy_compl (A : Finset ι) : G.entropy Aᶜ = G.entropy A := by
  obtain ⟨W, hW, he⟩ := G.exists_min_cut A
  obtain ⟨U, hU, hu⟩ := G.exists_min_cut Aᶜ
  apply le_antisymm
  · rw [he]
    simpa using G.entropy_le_cutWeight (hW.compl G)
  · rw [hu]
    simpa using G.entropy_le_cutWeight (hU.compl G)

@[simp]
theorem entropy_univ : G.entropy Finset.univ = 0 := by
  simpa using G.entropy_compl (∅ : Finset ι)

end

variable [DecidableEq ι]

/-- The entropy vector of a unit Bell pair between boundary colors `a` and `b`. -/
noncomputable def bellEntropy (a b : ι) (A : Finset ι) : ℝ :=
  if (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) then 1 else 0

/-- The unit-weight edge between two boundary vertices. -/
noncomputable def bellGraph (a b : ι) : BoundaryWeightedGraph (Fin 2) ι where
  weight := fun _ ↦ 1
  boundary i := some (if i = 0 then a else b)

@[simp]
theorem entropy_bellGraph (a b : ι) (A : Finset ι) :
    (bellGraph a b).entropy A = bellEntropy a b A := by
  obtain ⟨W, hW, he⟩ := (bellGraph a b).exists_min_cut A
  rw [he]
  have h0 : (0 : Fin 2) ∈ W ↔ a ∈ A := hW 0 a (by simp [bellGraph])
  have h1 : (1 : Fin 2) ∈ W ↔ b ∈ A := hW 1 b (by simp [bellGraph])
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · have h : W = Finset.univ := Finset.ext (by simp [Fin.forall_fin_two, h0, h1, ha, hb])
    simp [h, bellEntropy, ha, hb]
  · have h : W = {0} := Finset.ext (by simp [Fin.forall_fin_two, h0, h1, ha, hb])
    simp [h, cutWeight, hc0, bellGraph, bellEntropy, ha, hb]
  · have h : W = {1} := Finset.ext (by simp [Fin.forall_fin_two, h0, h1, ha, hb])
    simp [h, cutWeight, hc1, bellGraph, bellEntropy, ha, hb]
  · have h : W = ∅ := Finset.ext (by simp [Fin.forall_fin_two, h0, h1, ha, hb])
    simp [h, bellEntropy, ha, hb]

/-- Pair a linear entropy inequality with an entropy vector, using all subsets of colors. -/
noncomputable def entropyPairing [Fintype ι] (c s : Finset ι → ℝ) : ℝ :=
  ∑ A, c A * s A

/-- Mutual information of the two atomic boundary colors. -/
noncomputable def mutualInformation (s : Finset ι → ℝ) (a b : ι) : ℝ :=
  s {a} + s {b} - s {a, b}

theorem mutualInformation_bellEntropy {a b : ι} (hab : a ≠ b) :
    mutualInformation (bellEntropy a b) a b = 2 := by
  simp [mutualInformation, bellEntropy, hab, Ne.symm hab, one_add_one_eq_two]

end BoundaryWeightedGraph
