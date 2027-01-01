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
# Mathoverflow 516913: Boundedness of deletions giving a unique Hamiltonian cycle in a grid

Let $\mathcal M(m,n)$ be the minimum number of vertices that must be deleted from the
$m\times n$ grid graph so that the remaining induced subgraph has exactly one Hamiltonian cycle.
Hamiltonian cycles are identified when they have the same edges, ignoring the starting point
and the direction. The conjecture states that, for $m\ge2$, $\mathcal M(m,n)$ remains bounded
as $n$ varies over $n\ge3$ if and only if $m=2$ or $4\mid m$.

*References:*
- [mathoverflow/516913](https://mathoverflow.net/questions/516913).
- Asked by [*Maxime Jaccon*](https://mathoverflow.net/users/589392/maxime-jaccon).
-/

@[expose] public section

namespace Mathoverflow516913

open SimpleGraph

/-- The $m\times n$ grid graph, the Cartesian product of two path graphs. -/
def grid (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  pathGraph m □ pathGraph n

/-- Deleting the vertices in $D$ from the $m\times n$ grid leaves an induced subgraph with
exactly one Hamiltonian cycle. -/
def LeavesUniqueCycle (m n : ℕ) (D : Finset (Fin m × Fin n)) : Prop :=
  ((grid m n).induce {v | v ∉ D}).IsUniquelyHamiltonian

/-- The minimum number of vertices whose deletion from the $m\times n$ grid leaves exactly one
Hamiltonian cycle. -/
noncomputable def minDeletions (m n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ D : Finset (Fin m × Fin n), D.card = d ∧ LeavesUniqueCycle m n D}

/-- For every $m\ge2$, the sequence $\mathcal M(m,n)$ for $n\ge3$ is bounded if and only if
$m=2$ or $4$ divides $m$. Boundedness includes the existence of a suitable deletion set for
every such $n$. -/
@[category research open, AMS 5]
theorem mathoverflow_516913 :
    ∀ m : ℕ, 2 ≤ m →
      ((∃ B : ℕ, ∀ n : ℕ, 3 ≤ n →
          (∃ D : Finset (Fin m × Fin n), LeavesUniqueCycle m n D) ∧
          minDeletions m n ≤ B) ↔
        (m = 2 ∨ 4 ∣ m)) := by
  sorry

/-- For every $m\ge3$ with $4\nmid m$, does the minimum deletion count $\mathcal M(m,n)$ tend
to infinity as $n\to\infty$? Equivalently, for each deletion budget $B$, does every
sufficiently long grid of width $m$ have no deletion set of cardinality at most $B$ that leaves
exactly one Hamiltonian cycle? -/
@[category research open, question, AMS 5]
theorem mathoverflow_516913.variants.limit :
    ∀ m : ℕ, 3 ≤ m → ¬ 4 ∣ m →
      ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ D : Finset (Fin m × Fin n), LeavesUniqueCycle m n D → B < D.card := by
  sorry

end Mathoverflow516913
