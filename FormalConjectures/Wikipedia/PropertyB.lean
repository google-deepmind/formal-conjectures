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
# The Property B Number

For an `n`-uniform finite hypergraph, Property B means that the vertices admit a two-colouring
with no monochromatic edge. The number `m(n)` is the minimum number of edges in an `n`-uniform
hypergraph without Property B.

*References:*
- [Wikipedia: Property B](https://en.wikipedia.org/wiki/Property_B)
- [EL75] Erdős, Paul, and László Lovász. "Problems and results on 3-chromatic hypergraphs and some
  related questions." Infinite and Finite Sets (1975), 609-627.
  https://www.renyi.hu/~p_erdos/1975-34.pdf
- [GL24] Grill, Karl, and Daniel Linzmayer. "Improved Lower Bounds for Property B."
  https://arxiv.org/abs/2403.05674
- [Erdős Problems: Property B](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/PropertyB.html)
-/

@[expose] public section

open Filter Set

namespace PropertyBNumber

/-- An `n`-uniform finite set system that does not have Property B. -/
def IsCounterexample {m v : ℕ} (n : ℕ) (A : Fin m → Finset (Fin v)) : Prop :=
  (∀ i, (A i).card = n) ∧ ¬Finset.HasPropertyB (Finset.univ.image A)

/-- The possible edge counts of finite `n`-uniform hypergraphs without Property B. -/
def counterexampleSizes (n : ℕ) : Set ℕ :=
  {m | ∃ (v : ℕ) (A : Fin m → Finset (Fin v)), IsCounterexample n A}

/-- The Property B number `m(n)`: the minimum number of edges in an `n`-uniform hypergraph
without Property B. -/
noncomputable def propertyBNumber (n : ℕ) : ℕ :=
  sInf (counterexampleSizes n)

/-- With no edges there is nothing to colour, so every counterexample has an edge. -/
@[category API, AMS 5]
theorem ne_zero_of_mem_counterexampleSizes {n m : ℕ} (h : m ∈ counterexampleSizes n) :
    m ≠ 0 := by
  rintro rfl
  obtain ⟨v, A, -, hA⟩ := h
  exact hA ⟨0, by simp⟩

/-- The first Property B number is `m(1) = 1`. -/
@[category research solved, AMS 5]
theorem propertyBNumber_one : propertyBNumber 1 = 1 := by
  have h : 1 ∈ counterexampleSizes 1 :=
    ⟨1, fun _ => {0}, fun _ => rfl, by unfold Finset.HasPropertyB; decide⟩
  exact le_antisymm (Nat.sInf_le h)
    (Nat.one_le_iff_ne_zero.mpr (ne_zero_of_mem_counterexampleSizes (Nat.sInf_mem ⟨1, h⟩)))

/-- Two edges with at least two vertices each can always be properly `2`-coloured: colour one
vertex of each edge (a common one, if there is one) with `1` and everything else with `0`. -/
@[category API, AMS 5]
theorem hasPropertyB_of_subset_pair {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {e₁ e₂ : Finset α} (hF : F ⊆ {e₁, e₂}) (h₁ : 1 < e₁.card) (h₂ : 1 < e₂.card) :
    F.HasPropertyB := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ : ∃ z₁ ∈ e₁, ∃ z₂ ∈ e₂, z₁ = z₂ ∨ Disjoint e₁ e₂ := by
    by_cases h : Disjoint e₁ e₂
    · obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
      obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp (by omega : 0 < e₂.card)
      exact ⟨z₁, hz₁, z₂, hz₂, .inr h⟩
    · obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp h
      exact ⟨z, hz, z, hz', .inl rfl⟩
  refine ⟨fun x => if x = z₁ ∨ x = z₂ then 1 else 0, fun e he => ?_⟩
  rcases Finset.mem_insert.mp (hF he) with rfl | he
  · obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne h₁ z₁
    refine ⟨z₁, hz₁, w, hw, ?_⟩
    have : w ≠ z₂ := by
      rintro rfl
      rcases hz with rfl | hd
      · exact hwz rfl
      · exact Finset.disjoint_left.mp hd hw hz₂
    simp [hwz, this]
  · rw [Finset.mem_singleton.mp he]
    obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne h₂ z₂
    refine ⟨z₂, hz₂, w, hw, ?_⟩
    have : w ≠ z₁ := by
      rintro rfl
      rcases hz with rfl | hd
      · exact hwz rfl
      · exact Finset.disjoint_left.mp hd hz₁ hw
    simp [hwz, this]

/-- The second Property B number is `m(2) = 3`. -/
@[category research solved, AMS 5]
theorem propertyBNumber_two : propertyBNumber 2 = 3 := by
  have h : 3 ∈ counterexampleSizes 2 :=
    ⟨3, ![{0, 1}, {0, 2}, {1, 2}], by decide, by unfold Finset.HasPropertyB; decide⟩
  refine le_antisymm (Nat.sInf_le h) (le_csInf ⟨3, h⟩ fun m ⟨v, A, hc, hB⟩ => ?_)
  by_contra hm
  have hm0 := ne_zero_of_mem_counterexampleSizes ⟨v, A, hc, hB⟩
  refine hB (hasPropertyB_of_subset_pair (e₁ := A ⟨0, by omega⟩) (e₂ := A ⟨m - 1, by omega⟩)
    (fun e he => ?_) (by rw [hc]; norm_num) (by rw [hc]; norm_num))
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  rcases (by omega : i.val = 0 ∨ i.val = m - 1) with h | h
  · simp [show i = ⟨0, by omega⟩ from Fin.ext h]
  · simp [show i = ⟨m - 1, by omega⟩ from Fin.ext h]

/-- The third Property B number is `m(3) = 7`. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000080"]
theorem propertyBNumber_three : propertyBNumber 3 = 7 := by
  sorry

/-- The fourth Property B number is `m(4) = 23`. -/
@[category research solved, AMS 5]
theorem propertyBNumber_four : propertyBNumber 4 = 23 := by
  sorry

/-- Bounds for the fifth Property B number using the earlier lower bound of 29.
[GL24, Theorem 1] improves the lower bound to 32. -/
@[category research solved, AMS 5]
theorem propertyBNumber_five_bounds :
    29 ≤ propertyBNumber 5 ∧ propertyBNumber 5 ≤ 51 := by
  sorry

/-- Erdős and Lovász conjectured that `m(n) = Θ(n * 2^n)`. -/
@[category research open, AMS 5]
theorem erdos_lovasz_conjecture :
    (fun n : ℕ ↦ (propertyBNumber n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) * 2 ^ n) := by
  sorry

end PropertyBNumber
