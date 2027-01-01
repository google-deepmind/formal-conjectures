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

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Integer lattice graphs

The nearest-neighbor graph of the integer lattice in any finite dimension.
-/

@[expose] public section

namespace SimpleGraph

/-- The graph of $\mathbb Z^d$, with edges between vertices differing by $\pm 1$ in
exactly one coordinate. -/
def integerLattice (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj a b := ∃ i : Fin d, (∀ j, j ≠ i → a j = b j) ∧ |a i - b i| = 1
  symm := by
    constructor
    rintro a b ⟨i, hj, hi⟩
    refine ⟨i, fun j hji ↦ (hj j hji).symm, ?_⟩
    rwa [abs_sub_comm]
  loopless := by
    constructor
    rintro a ⟨i, _, hi⟩
    simp at hi

instance (d : ℕ) : DecidableRel (integerLattice d).Adj := by
  unfold integerLattice
  infer_instance

end SimpleGraph
