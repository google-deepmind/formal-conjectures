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
# Rainbow independent sets under a maximum degree bound

Xinmin Hou and Tongchang Miao,
*Rainbow Independent Sets in Cycles and Graphs of Maximum Degree Two*.

*References:*
- [arXiv:2612.38967v1, Problem 3.1](https://arxiv.org/pdf/2612.38967v1#page=8)
-/

@[expose] public section

namespace Arxiv.«2612.38967»

/-- The unknown uniform threshold for maximum degree $k$, set size $n$
and target size $m$. -/
def rainbow_threshold.answer (k n m : ℕ) : ℕ := sorry

/--
Problem 3.1. For integers $k \ge 3$ and $1 \le m \le n$, determine the least number of
colours $r$ such that in every finite simple graph of maximum degree at most $k$, every
indexed family of $r$ independent sets of size $n$ has a rainbow independent set of size $m$.
The sets may repeat. The $m$ vertices must be distinct and come from distinct indices.
-/
@[category research open, question value, AMS 5]
theorem rainbow_threshold :
    ∀ k n m : ℕ, 3 ≤ k → 1 ≤ m → m ≤ n →
      IsLeast {r : ℕ | ∀ (v : ℕ) (G : SimpleGraph (Fin v)),
        (∀ x, (G.neighborSet x).ncard ≤ k) →
        ∀ I : Fin r → Finset (Fin v), (∀ i, (I i).card = n ∧ G.IsIndepSet (I i)) →
        ∃ (c : Fin m ↪ Fin r) (f : Fin m ↪ Fin v), (∀ i, f i ∈ I (c i)) ∧
          G.IsIndepSet (Set.range f)}
        (rainbow_threshold.answer k n m) := by
  sorry

end Arxiv.«2612.38967»
