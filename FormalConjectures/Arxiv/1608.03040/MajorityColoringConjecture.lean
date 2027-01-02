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
# The majority 3-coloring conjecture for digraphs

*References:*
* [KOSZW17] Kreutzer, S., Oum, S., Seymour, P., van der Zypen, D. and Wood, D. R. (2017).
  "Majority colourings of digraphs." *Electron. J. Combin.* 24(2), #P2.25.
  [arXiv:1608.03040](https://arxiv.org/abs/1608.03040)
-/

@[expose] public section

namespace MajorityColoringConjecture

/--
A coloring `c : V → Fin k` of a finite digraph `D` is a **majority `k`-coloring** if for
every vertex `v`, at most half of its out-neighbors receive the same color as `v`.
-/
def IsMajorityColoring {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ v : V,
    2 * (Finset.univ.filter fun u => D.Adj v u ∧ c u = c v).card ≤
      (Finset.univ.filter fun u => D.Adj v u).card

/--
**The majority 3-coloring conjecture (Kreutzer, Oum, Seymour, van der Zypen and Wood [KOSZW17]).**

Every finite loopless directed graph admits a majority 3-coloring.
-/
@[category research open, AMS 5]
theorem majority_coloring_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) → ∃ c : V → Fin 3, IsMajorityColoring D c := by
  sorry

/--
**Kreutzer–Oum–Seymour–van der Zypen–Wood (2017): every finite loopless digraph has a majority
4-coloring.**

*Reference:* [KOSZW17], Theorem 1.
-/
@[category research solved, AMS 5]
theorem majority_coloring_conjecture.variants.four_colors :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) → ∃ c : V → Fin 4, IsMajorityColoring D c := by
  sorry

/-- The directed 3-cycle `0 → 1 → 2 → 0`. -/
def directedTriangle : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

instance : DecidableRel directedTriangle.Adj := by
  intro u v; unfold directedTriangle; infer_instance

@[category test, AMS 5]
theorem empty_digraph_majority_three_colorable (n : ℕ) :
    ∃ c : Fin n → Fin 3, IsMajorityColoring (⟨fun _ _ => False⟩ : Digraph (Fin n)) c := by
  refine ⟨fun _ => 0, fun v => ?_⟩
  simp

@[category test, AMS 5]
theorem directed_triangle_majority_three_colorable :
    ∃ c : Fin 3 → Fin 3, IsMajorityColoring directedTriangle c := by
  refine ⟨id, ?_⟩
  unfold IsMajorityColoring
  decide

@[category test, AMS 5]
theorem directed_triangle_not_majority_one_colorable :
    ¬ ∃ c : Fin 3 → Fin 1, IsMajorityColoring directedTriangle c := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have hc01 : c 1 = c 0 := Subsingleton.elim _ _
  have hfilt : (Finset.univ.filter fun u : Fin 3 => directedTriangle.Adj 0 u ∧ c u = c 0) = {1} := by
    ext u; fin_cases u <;> simp [directedTriangle, hc01]
  have hout : (Finset.univ.filter fun u : Fin 3 => directedTriangle.Adj 0 u) = {1} := by
    ext u; fin_cases u <;> simp [directedTriangle]
  rw [hfilt, hout] at h0
  norm_num at h0

end MajorityColoringConjecture
