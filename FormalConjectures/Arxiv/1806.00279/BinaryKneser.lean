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
# Colouring binary Kneser graphs in odd dimension

* F. Ihringer,
  [The Chromatic Number of the $q$-Kneser Graph for $q ≥ 5$](https://arxiv.org/abs/1806.00279),
  abstract and Section 1.
-/

@[expose] public section

namespace Arxiv.«1806.00279»

/-- The $k$-dimensional subspaces of the binary vector space of dimension $2k+1$. -/
abbrev Vertex (k : ℕ) :=
  {U : Submodule (ZMod 2) (Fin (2 * k + 1) → ZMod 2) // Module.finrank (ZMod 2) U = k}

/-- Two positive-dimensional subspaces are adjacent if they intersect trivially. -/
def binaryKneser (k : ℕ) (hk : 0 < k) : SimpleGraph (Vertex k) where
  Adj U V := Disjoint U.val V.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    constructor
    intro U h
    have heq := U.property
    rw [disjoint_self.mp h, finrank_bot] at heq
    exact hk.ne heq

/-- A shared nonzero vector rules out adjacency, even when the vertices are distinct. -/
@[category test, AMS 5 51]
theorem not_adj_of_common_vector {k : ℕ} (hk : 0 < k) {U V : Vertex k}
    {x : Fin (2 * k + 1) → ZMod 2} (hx : x ≠ 0) (hu : x ∈ U.val) (hv : x ∈ V.val) :
    ¬ (binaryKneser k hk).Adj U V := by
  intro h
  exact hx (Submodule.disjoint_def.mp h x hu hv)

/-- The chromatic number sought at rank $k$. -/
def binary_kneser_chromatic.answer : ℕ → ℕ := sorry

/-- Determine the chromatic number of the binary $q$-Kneser graph for $n = 2k+1$
and $k ≥ 4$. The binary case of [Ihringer, Theorem 1.2](https://arxiv.org/pdf/1806.00279#page=1)
for $n > 2k$ assumes $n ≥ 2k+2$. -/
@[category research open, question value, AMS 5 51]
theorem binary_kneser_chromatic (k : ℕ) (hk : 4 ≤ k) :
    (binaryKneser k (by omega)).chromaticNumber = binary_kneser_chromatic.answer k := by
  sorry

end Arxiv.«1806.00279»
