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
public import Mathlib.Data.Finset.Basic

/-!
# Finite bipartite offset graphs

The two parts have indices $0,\ldots,m$ and $0,\ldots,m-1$, respectively.
An edge joins a left index $i$ and a right index $j$ if $j-i$ belongs
to a prescribed finite set of integers.
-/

@[expose] public section

namespace SimpleGraph

/-- The bipartite offset graph with left part of size `m + 1` and right part of size `m`.
A left vertex `i` and a right vertex `j` are adjacent when the integer difference
`j - i` belongs to `D`. -/
def bipartiteOffsetGraph (m : ℕ) (D : Finset ℤ) : SimpleGraph (Fin (m + 1) ⊕ Fin m) where
  Adj u v := match u, v with
    | .inl i, .inr j => (j.val : ℤ) - (i.val : ℤ) ∈ D
    | .inr j, .inl i => (j.val : ℤ) - (i.val : ℤ) ∈ D
    | _, _ => False
  symm.symm u v h := by
    cases u <;> cases v <;> exact h
  loopless.irrefl v := by
    cases v <;> intro h <;> exact h

-- A negative offset gives an edge from a larger left index to a smaller right index.
example :
    (bipartiteOffsetGraph 2 ({-1, 0} : Finset ℤ)).Adj (.inl 1) (.inr 0) := by
  change (-1 : ℤ) ∈ ({-1, 0} : Finset ℤ)
  decide

-- An offset absent from the palette does not give an edge.
example :
    ¬ (bipartiteOffsetGraph 2 ({-1, 0} : Finset ℤ)).Adj (.inl 0) (.inr 1) := by
  change ¬ ((1 : ℤ) ∈ ({-1, 0} : Finset ℤ))
  decide

-- Two vertices in the left part are not adjacent.
example :
    ¬ (bipartiteOffsetGraph 2 ({-1, 0} : Finset ℤ)).Adj (.inl 0) (.inl 1) := by
  change ¬ False
  simp

end SimpleGraph
