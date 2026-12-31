/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 64

*References:*
- [erdosproblems.com/64](https://www.erdosproblems.com/64)
- [Ca25] Carr, A., *Cycles of Length 4 or 8 in Graphs with Diameter 2 and Minimum Degree at Least
  3*, [arXiv:2508.19302](https://arxiv.org/abs/2508.19302) (2025).
- [Te26] Temeller, M. C., *Partial result on Erdős #64: graphs of diameter ≤ 3 and minimum degree
  ≥ 4 contain a 4-cycle or an 8-cycle* (2026),
  [GitHub](https://github.com/zey9310/zey9310-math/issues/1); proof claim 383 on
  [erdosproblems.com/forum/thread/64/proof-claims](https://www.erdosproblems.com/forum/thread/64/proof-claims).
-/

@[expose] public section

namespace Erdos64

/--
Does every finite graph with minimum degree at least $3$
contain a cycle of length $2^k$ for some $k \geq 2$?
-/
@[category research open, question, AMS 5]
theorem erdos_64 :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  sorry

/--
The case of minimum degree at least $4$ and diameter at most $3$, proved by Temeller [Te26]: such a
graph contains a cycle of length $4$ or $8$. This extends Carr's theorem for diameter $2$ [Ca25].
Diameter at most $3$ is written as `G.ediam ≤ 3`; a disconnected graph has infinite `ediam`, so the
hypothesis includes connectivity.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000017"]
theorem erdos_64.variants.minDegree_ge_four_ediam_le_three_four_or_eight :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 4 → G.ediam ≤ 3 → ∃ (v : V) (c : G.Walk v v),
            c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  sorry

/--
Consequently `erdos_64` holds for graphs of minimum degree at least $4$ and diameter at most $3$
[Te26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000017"]
theorem erdos_64.variants.minDegree_ge_four_ediam_le_three :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 4 → G.ediam ≤ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  sorry

/--
The case of minimum degree at least $3$ and diameter at most $3$: every such finite graph contains
a cycle of length $4$ or $8$. This strictly generalizes both Carr's theorem for diameter $2$ [Ca25]
and Temeller's theorem for minimum degree at least $4$ [Te26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000055"]
theorem erdos_64.variants.minDegree_ge_three_ediam_le_three_four_or_eight :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 3 → G.ediam ≤ 3 → ∃ (v : V) (c : G.Walk v v),
            c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  sorry

/--
Consequently `erdos_64` holds for all finite graphs with minimum degree at least $3$ and diameter
at most $3$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000055"]
theorem erdos_64.variants.minDegree_ge_three_ediam_le_three :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 3 → G.ediam ≤ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  sorry

-- TODO(firsching): add more context

end Erdos64
