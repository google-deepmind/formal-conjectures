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
# The $q$-analog of the middle levels problem

* Tuvi Etzion, [The q-Analog of the Middle Levels Problem](https://arxiv.org/abs/1303.7110),
  Conjecture 1.
-/

@[expose] public section

namespace Arxiv.«1303.7110»

variable (K : Type) [Field K] (k : ℕ)

/-- The two middle ranks of the subspace lattice of $K^{2k+1}$. -/
abbrev MiddleLevel :=
  {U : Submodule K (Fin (2 * k + 1) → K) //
    Module.finrank K U = k ∨ Module.finrank K U = k + 1}

/-- Two vertices are adjacent when one subspace properly contains the other. -/
def middleLevelsGraph : SimpleGraph (MiddleLevel K k) where
  Adj U V := U.val < V.val ∨ V.val < U.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => lt_irrefl _ (h.elim id id)⟩

/-- Each edge joins the two different ranks. -/
@[category test, AMS 5 51]
theorem adjacent_ranks_ne {U V : MiddleLevel K k} (h : (middleLevelsGraph K k).Adj U V) :
    Module.finrank K U.val ≠ Module.finrank K V.val := by
  rcases h with h | h
  · exact (Submodule.finrank_lt_finrank_of_lt h).ne
  · exact (Submodule.finrank_lt_finrank_of_lt h).ne'

open scoped Classical in
/-- Etzion's Conjecture 1. Over every finite field, the inclusion graph on the
$k$- and $(k+1)$-dimensional subspaces of $K^{2k+1}$ has a Hamiltonian cycle
for every $k ≥ 1$. -/
@[category research open, AMS 5 51]
theorem middle_levels [Finite K] (hk : 1 ≤ k) :
    ∃ U, ∃ p : (middleLevelsGraph K k).Walk U U, p.IsHamiltonianCycle := by
  sorry

end Arxiv.«1303.7110»
