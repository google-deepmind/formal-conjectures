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
# Couples-are-Forever

Conway's game Couples-are-Forever starts with one heap of `n` coins. A move selects a heap with more
than two coins and breaks it into two nonempty heaps. The player who cannot move loses. It is open
whether the sequence of nimbers (Grundy values) of this game is periodic. The first player loses
for only 14 values of `n` up to 50 million.

*Reference:* [arxiv/2609.30302](https://arxiv.org/abs/2609.30302)
**Hull Games of Induced Path Convexities in Graphs**
by *Eurinardo Costa, Leon Almeida, Rudini Sampaio*
-/

@[expose] public section

namespace Arxiv.«2609.30302»

/-- The nimber of a heap of `n` coins in Couples-are-Forever: heaps of at most two coins have
nimber `0`, and a larger heap has the least nimber not reached by breaking it into two nonempty
heaps of sizes `a` and `n - a`. -/
noncomputable def grundy (n : ℕ) : ℕ :=
  if n ≤ 2 then 0 else
    sInf {m | ∀ a ∈ Finset.Ico 1 n, m ≠ grundy a ^^^ grundy (n - a)}
termination_by n
decreasing_by
  all_goals
    simp only [Finset.mem_Ico] at *
    omega

/-- The nimber sequence of Couples-are-Forever is eventually periodic. -/
@[category research open, question, AMS 5 91]
theorem couples_are_forever_eventually_periodic :
    ∃ p, 0 < p ∧ ∃ N, ∀ n ≥ N, grundy (n + p) = grundy n := by
  sorry

end Arxiv.«2609.30302»
