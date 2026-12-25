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
# The lucky labeling conjecture

*References:*
* [CGZ09] Czerwiński, S., Grytczuk, J. and Żelazny, W. (2009). "Lucky labelings of graphs."
  *Information Processing Letters* 109(18), pp. 1078--1081.
* [KK26] Koutsoutis, A. and Koutsoutis, J. (2026). "An elementary proof of a tight Δ+1 bound
  for the additive chromatic number." [arXiv:2610.30174](https://arxiv.org/abs/2610.30174)
-/

@[expose] public section

open SimpleGraph

namespace LuckyLabelingConjecture

/-- The **neighbor sum** `S(v) = ∑_{u ~ v} c(u)` of a vertex labeling `c : V → ℕ`. -/
def neighborSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, c u

/--
A labeling `c : V → ℕ` is a **`k`-lucky labeling** of `G` if every label lies in
`{1, …, k}` and adjacent vertices have distinct neighbor sums.
-/
def IsLuckyLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : V → ℕ) : Prop :=
  (∀ v, 1 ≤ c v ∧ c v ≤ k) ∧ ∀ ⦃u v : V⦄, G.Adj u v → neighborSum G c u ≠ neighborSum G c v

/-- `G` admits a lucky labeling with labels in `{1, …, k}`. -/
def HasLuckyLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  ∃ c : V → ℕ, IsLuckyLabeling G k c

/--
**The lucky labeling conjecture (Czerwiński, Grytczuk and Żelazny [CGZ09]).**

Every finite simple graph `G` that is `k`-colorable admits a lucky labeling with labels in
`{1, …, k}`, i.e., `η(G) ≤ χ(G)`.
-/
@[category research open, AMS 5]
theorem lucky_labeling_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
      G.Colorable k → HasLuckyLabeling G k := by
  sorry

/--
**Every finite simple graph admits a `(Δ(G) + 1)`-lucky labeling.**

*Reference:* [KK26] ([arXiv:2610.30174](https://arxiv.org/abs/2610.30174)).
-/
@[category research solved, AMS 5]
theorem lucky_labeling_conjecture.variants.maxDegree_add_one :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasLuckyLabeling G (G.maxDegree + 1) := by
  sorry

/--
**Czerwiński–Grytczuk–Żelazny (2009): every finite tree admits a 2-lucky labeling.**

*Reference:* [CGZ09].
-/
@[category research solved, AMS 5]
theorem lucky_labeling_conjecture.variants.tree :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → HasLuckyLabeling G 2 := by
  sorry

@[category test, AMS 5]
theorem edgeless_hasLuckyLabeling_one (n : ℕ) :
    HasLuckyLabeling (⊥ : SimpleGraph (Fin n)) 1 := by
  refine ⟨fun _ => 1, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  intro u v huv
  exact False.elim huv

@[category test, AMS 5]
theorem complete_three_hasLuckyLabeling_three :
    HasLuckyLabeling (⊤ : SimpleGraph (Fin 3)) 3 := by
  refine ⟨fun i => i.val + 1, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [neighborSum] <;> decide

@[category test, AMS 5]
theorem complete_two_not_hasLuckyLabeling_one :
    ¬ HasLuckyLabeling (⊤ : SimpleGraph (Fin 2)) 1 := by
  rintro ⟨c, hbound, hne⟩
  have h0 : c 0 = 1 := by have := hbound 0; omega
  have h1 : c 1 = 1 := by have := hbound 1; omega
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have h := hne hadj
  have hs0 : neighborSum (⊤ : SimpleGraph (Fin 2)) c 0 = c 1 := by
    have : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
    simp [neighborSum, this]
  have hs1 : neighborSum (⊤ : SimpleGraph (Fin 2)) c 1 = c 0 := by
    have : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
    simp [neighborSum, this]
  rw [hs0, hs1, h0, h1] at h
  exact h rfl

end LuckyLabelingConjecture
