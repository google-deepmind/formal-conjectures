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
# Natural densities of balanced-ternary support orbits

*References:*
- [Butterfly, MathOverflow 510795](https://mathoverflow.net/questions/510795)
-/

@[expose] public section

namespace Mathoverflow510795

open Filter Topology

/-- A residue of two represents $-1$ with a carry. The next quotient is
therefore $\lfloor(x+1)/3\rfloor$ for all three residues. -/
def supportMap : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * supportMap ((n + 2) / 3) + if (n + 1) % 3 = 0 then 0 else 1
termination_by x => x
decreasing_by omega

@[category test, AMS 11]
theorem support_five : supportMap 5 = 7 := by decide +kernel

/-- Count positive starts at most $N$ reaching the specified cycle. -/
noncomputable def basinCount (C : Set ℕ) (N : ℕ) : ℕ :=
  {x ∈ Set.Icc 1 N | ∃ t : ℕ, supportMap^[t] x ∈ C}.ncard

/-- Does each of the four nontrivial basins have a natural density? -/
@[category research open, question, AMS 11 37]
theorem basin_densities :
    ∀ C ∈ ({ {2, 3}, {6}, {7}, {14, 15} } : Set (Set ℕ)),
      ∃ d : ℝ, Tendsto (fun N : ℕ ↦ (basinCount C N : ℝ) / N) atTop (𝓝 d) := by
  sorry

end Mathoverflow510795
