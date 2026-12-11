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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Paley graphs

The Paley graph on the integers modulo a prime congruent to 1 modulo 4.
-/

@[expose] public section

namespace PaleyGraph

/-- The Paley graph on $\mathbb{Z}/p\mathbb{Z}$: distinct $i$ and $j$ are adjacent when
$i - j$ or $j - i$ is a square. For a prime $p \equiv 1 \pmod 4$ the two conditions agree,
because $-1$ is a square; see `paleyGraph_adj`. -/
def paleyGraph (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun i j => IsSquare (i - j)

/-- For a prime $p \equiv 1 \pmod 4$, adjacency in the Paley graph is the usual one-sided
condition: $i \ne j$ and $i - j$ is a square. -/
theorem paleyGraph_adj {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) (i j : ZMod p) :
    (paleyGraph p).Adj i j ↔ i ≠ j ∧ IsSquare (i - j) := by
  have hneg : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hsymm : IsSquare (j - i) → IsSquare (i - j) := fun h => by
    have := hneg.mul h
    rwa [neg_one_mul, neg_sub] at this
  simp only [paleyGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨hne, h⟩ => ⟨hne, h.elim id hsymm⟩, fun ⟨hne, h⟩ => ⟨hne, Or.inl h⟩⟩

/-- In the Paley graph on $5$ vertices, $0$ and $1$ are adjacent. -/
theorem paleyGraph_five_adj : (paleyGraph 5).Adj 0 1 := by
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inr ⟨1, by decide⟩⟩

/-- In the Paley graph on $5$ vertices, $0$ and $2$ are not adjacent: the Paley graph on $5$
vertices is the $5$-cycle. -/
theorem paleyGraph_five_not_adj : ¬ (paleyGraph 5).Adj 0 2 := by
  rw [paleyGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨r, hr⟩ | ⟨r, hr⟩⟩ <;> revert r <;> decide

end PaleyGraph
