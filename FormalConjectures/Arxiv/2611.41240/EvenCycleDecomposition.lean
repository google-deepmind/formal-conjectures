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
# A triangle-free four-regular graph without an even cycle decomposition

Alex Diko and Ján Mazák, *Even cycle decompositions of small regular graphs*.

*References:*
- [arXiv:2611.41240v1, Question 4](https://arxiv.org/pdf/2611.41240v1#page=13)
-/

@[expose] public section

namespace Arxiv.«2611.41240»

/--
Markström's question (Question 4): is there a finite simple $3$-vertex-connected
$4$-regular graph of girth at least four whose edge set cannot be partitioned into
even cycles? Here $3$-vertex-connected means having more than three vertices and
remaining connected after deletion of any set of fewer than three vertices.
-/
@[category research open, question, AMS 5]
theorem no_even_cycle_decomposition :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsKConnected 3 ∧
      (∀ v, (G.neighborSet v).ncard = 4) ∧ 4 ≤ G.girth ∧
      ¬ ∃ (k : ℕ) (v : Fin k → Fin n) (w : ∀ i, G.Walk (v i) (v i)),
        (∀ i, (w i).IsCycle ∧ Even (w i).length) ∧
        (∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges) := by
  sorry

end Arxiv.«2611.41240»
