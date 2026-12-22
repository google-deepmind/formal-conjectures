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
# The 1-2 conjecture (Przybyło–Woźniak 2010)

*References:*
* [PW10] Przybyło, J. and Woźniak, M. (2010). "On a 1, 2 Conjecture."
  *Discrete Mathematics & Theoretical Computer Science* 12(1), pp. 101--108.
* [Ka11] Kalkowski, M. (2011). "A note on 1, 2-conjecture."
  *Electronic Journal of Combinatorics* 18(1), #P90.
* [PW11] Przybyło, J. and Woźniak, M. (2011). "Total weight choosability of graphs."
  *Electronic Journal of Combinatorics* 18(1), #P112.
-/

@[expose] public section

open SimpleGraph Finset

namespace OneTwoConjecture

variable {V : Type*} [Fintype V]

/-- The **total weighted degree** of a vertex `v` under a vertex weighting `wv` and an edge
weighting `we`: the vertex weight `wv v` plus the sum of the weights of all edges incident
to `v`. -/
def totalWeightedDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → ℕ) (we : Sym2 V → ℕ) (v : V) : ℕ :=
  wv v + ∑ e ∈ G.incidenceFinset v, we e

/-- A total weighting `(wv, we)` of `G` is **proper** (or **vertex-colouring**) if adjacent
vertices receive different total weighted degrees. -/
def IsProperTotalWeighting (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → ℕ) (we : Sym2 V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → totalWeightedDegree G wv we u ≠ totalWeightedDegree G wv we v

/-- `G` admits an **`(a, b)`-total weighting** if there exist a vertex weighting with values
in `{1, ..., a}` and an edge weighting with values in `{1, ..., b}` forming a proper total
weighting. -/
def HasTotalWeighting (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ) : Prop :=
  ∃ (wv : V → ℕ) (we : Sym2 V → ℕ),
    (∀ v, 1 ≤ wv v ∧ wv v ≤ a) ∧
    (∀ e ∈ G.edgeFinset, 1 ≤ we e ∧ we e ≤ b) ∧
    IsProperTotalWeighting G wv we

/--
**The 1-2 conjecture (Przybyło–Woźniak 2010).**

Every finite simple graph admits a total weighting assigning weights in `{1, 2}` to both its
vertices and its edges such that adjacent vertices have different total weighted degrees.
Unlike the 1-2-3 conjecture for edge-only weightings, no hypothesis excluding isolated edges is
needed because vertices also receive weights.
-/
@[category research open, AMS 5]
theorem one_two_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasTotalWeighting G 2 2 := by
  sorry

/--
**Kalkowski's theorem (2011): vertex weights in `{1, 2}` and edge weights in `{1, 2, 3}`
suffice for every finite simple graph.**

*Reference:* [Ka11].
-/
@[category research solved, AMS 5]
theorem one_two_conjecture.variants.kalkowski :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasTotalWeighting G 2 3 := by
  sorry

/-- Monotonicity of `HasTotalWeighting` in the allowed vertex and edge weight bounds. -/
@[category API, AMS 5]
theorem hasTotalWeighting_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (h : HasTotalWeighting G a₁ b₁) : HasTotalWeighting G a₂ b₂ := by
  rcases h with ⟨wv, we, hwv, hwe, hprop⟩
  exact ⟨wv, we, fun v => ⟨(hwv v).1, (hwv v).2.trans ha⟩,
    fun e he => ⟨(hwe e he).1, (hwe e he).2.trans hb⟩, hprop⟩

/-- Every edgeless graph admits a `(1, 1)`-total weighting, and hence a `(2, 2)`-total
weighting. -/
@[category test, AMS 5]
theorem hasTotalWeighting_bot :
    HasTotalWeighting (⊥ : SimpleGraph V) 2 2 := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => by simp, fun _ _ => by simp, ?_⟩
  intro u v huv
  exact absurd huv (by simp)

/-- Unlike the 1-2-3 conjecture, a single edge `K₂` admits a `(2, 2)`-total weighting
(vertex weights `1, 2` and edge weight `1` yield total sums `2` and `3`). -/
@[category test, AMS 5]
theorem hasTotalWeighting_K2 :
    HasTotalWeighting (completeGraph (Fin 2)) 2 2 := by
  refine ⟨fun v => if v = 0 then 1 else 2, fun _ => 1, ?_, fun _ _ => by simp, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v huv
    have h0 : totalWeightedDegree (completeGraph (Fin 2))
        (fun v => if v = 0 then 1 else 2) (fun _ => 1) 0 = 2 := by decide
    have h1 : totalWeightedDegree (completeGraph (Fin 2))
        (fun v => if v = 0 then 1 else 2) (fun _ => 1) 1 = 3 := by decide
    fin_cases u <;> fin_cases v <;> simp_all

/-- The triangle `K₃` admits a `(2, 2)`-total weighting (total sums `3, 4, 5`). -/
@[category test, AMS 5]
theorem hasTotalWeighting_K3 :
    HasTotalWeighting (completeGraph (Fin 3)) 2 2 := by
  let wv : Fin 3 → ℕ := fun v => if v = 2 then 2 else 1
  let we : Sym2 (Fin 3) → ℕ := fun e => if e = s(1, 2) then 2 else 1
  refine ⟨wv, we, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro e _; by_cases h : e = s(1, 2) <;> simp [we, h]
  · intro u v huv
    have h0 : totalWeightedDegree (completeGraph (Fin 3)) wv we 0 = 3 := by decide
    have h1 : totalWeightedDegree (completeGraph (Fin 3)) wv we 1 = 4 := by decide
    have h2 : totalWeightedDegree (completeGraph (Fin 3)) wv we 2 = 5 := by decide
    fin_cases u <;> fin_cases v <;> simp_all

/-- The complete graph `K₄` admits a `(2, 2)`-total weighting (total sums `4, 5, 6, 7`). -/
@[category test, AMS 5]
theorem hasTotalWeighting_K4 :
    HasTotalWeighting (completeGraph (Fin 4)) 2 2 := by
  let wv : Fin 4 → ℕ := fun v => if v.val < 2 then 1 else 2
  let we : Sym2 (Fin 4) → ℕ := fun e => if e = s(1, 3) ∨ e = s(2, 3) then 2 else 1
  refine ⟨wv, we, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro e _; by_cases h : e = s(1, 3) ∨ e = s(2, 3) <;> simp [we, h]
  · intro u v huv
    have h0 : totalWeightedDegree (completeGraph (Fin 4)) wv we 0 = 4 := by decide
    have h1 : totalWeightedDegree (completeGraph (Fin 4)) wv we 1 = 5 := by decide
    have h2 : totalWeightedDegree (completeGraph (Fin 4)) wv we 2 = 6 := by decide
    have h3 : totalWeightedDegree (completeGraph (Fin 4)) wv we 3 = 7 := by decide
    fin_cases u <;> fin_cases v <;> simp_all

/-- Weights in `{1}` alone do not suffice: in `K₂`, both endpoints must receive total
weighted degree `1 + 1 = 2`. -/
@[category test, AMS 5]
theorem not_hasTotalWeighting_one_one_K2 :
    ¬ HasTotalWeighting (completeGraph (Fin 2)) 1 1 := by
  rintro ⟨wv, we, hwv, hwe, hprop⟩
  refine hprop 0 1 (by decide) ?_
  have hw0 : wv 0 = 1 := by have := hwv 0; omega
  have hw1 : wv 1 = 1 := by have := hwv 1; omega
  have hinc0 : (completeGraph (Fin 2)).incidenceFinset 0 = {s(0, 1)} := by decide
  have hinc1 : (completeGraph (Fin 2)).incidenceFinset 1 = {s(0, 1)} := by decide
  simp [totalWeightedDegree, hw0, hw1, hinc0, hinc1]

end OneTwoConjecture
