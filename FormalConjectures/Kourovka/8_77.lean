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
# Conjecture 8.77

by D. G. Fon-Der-Flaass

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 8.77.
-/

@[expose] public section

namespace Kourovka.«8.77»

/--
Do there exist strongly regular graphs with parameters $\lambda=0$, $\mu=2$ of degree $k>10$?
Such graphs are known for $k=5$ and $k=10$, their automorphism groups are primitive permutation
groups of rank 3.

A strongly regular graph has finitely many vertices, so it is enough to look at graphs on
`Fin n`. Mathlib's `SimpleGraph.IsSRGWith` also holds for the empty graph with any $k$, so $n > 0$
is required. The examples for $k=5$ and $k=10$ are the Clebsch graph and the Gewirtz graph.
-/
@[category research open, question, AMS 5]
theorem kourovka_8_77 :
    ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), 0 < n ∧ 10 < k ∧
      G.IsSRGWith n k 0 2 := by
  sorry

end Kourovka.«8.77»
