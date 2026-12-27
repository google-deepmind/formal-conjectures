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
# The Alon–McDiarmid–Molloy conjecture on arc-disjoint directed cycles

Alon, McDiarmid and Molloy conjectured in 1996 that every `k`-regular directed graph with no
parallel arcs contains a collection of $\binom{k+1}{2}$ pairwise arc-disjoint directed cycles.
The bound would be best possible, since the complete symmetric digraph on `k + 1` vertices
(every pair joined by arcs in both directions) is `k`-regular and has only
$k(k+1)$ arcs, while every directed cycle uses at least two arcs. Thus it contains at most
$k(k+1)/2 = \binom{k+1}{2}$ pairwise arc-disjoint directed cycles.

They proved that such a digraph contains at least $\frac{3}{2^{19}} k^2$ arc-disjoint directed
cycles, and Alon later showed that every digraph of minimum outdegree at least `k` contains at
least $\frac{1}{128} k^2$ arc-disjoint directed cycles.

Here a directed graph is modelled by a `Digraph`, which has at most one arc in each direction
between two vertices, so the "no parallel arcs" condition holds automatically.

*References:*
* [Open Problem Garden] *Arc-disjoint directed cycles in regular directed graphs*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/arc_disjoint_directed_cycles_in_regular_directed_graphs)
* [AMM96] Alon, N., McDiarmid, C. and Molloy, M. (1996). "Edge-disjoint cycles in regular
  directed graphs." *Journal of Graph Theory* 22, 231–237.
-/

@[expose] public section

namespace AlonMcDiarmidMolloyConjecture

/-- A permutation `σ` describes a **directed cycle** of `D` if `σ` is a cycle (as a
permutation) and every vertex moved by `σ` has an arc to its image. Fixed points of `σ` are
the vertices not on the cycle. This allows directed $2$-cycles. -/
def IsDirectedCycle {V : Type*} (D : Digraph V) (σ : Equiv.Perm V) : Prop :=
  σ.IsCycle ∧ ∀ v, σ v ≠ v → D.Adj v (σ v)

/-- Two permutations are **arc-disjoint** if no vertex is moved by both to the same image. -/
def ArcDisjoint {V : Type*} (σ τ : Equiv.Perm V) : Prop :=
  ∀ v, σ v ≠ v → τ v ≠ v → σ v ≠ τ v

/-- The outdegree of `v` in a finite digraph. -/
def outDegree {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun w => D.Adj v w).card

/-- The indegree of `v` in a finite digraph. -/
def inDegree {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun w => D.Adj w v).card

/--
**The Alon–McDiarmid–Molloy conjecture** (1996).

Every nonempty finite loopless `k`-regular digraph contains `Nat.choose (k + 1) 2` pairwise
arc-disjoint directed cycles.
-/
@[category research open, AMS 5]
theorem alon_mcdiarmid_molloy_conjecture :
    ∀ k : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) →
      (∀ v, outDegree D v = k ∧ inDegree D v = k) →
      ∃ σ : Fin (Nat.choose (k + 1) 2) → Equiv.Perm V,
        (∀ i, IsDirectedCycle D (σ i)) ∧
        ∀ i j, i ≠ j → ArcDisjoint (σ i) (σ j) := by
  sorry

/-- The transposition `(0 1)` on `Fin 2`. -/
def swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- The directed $2$-cycle `0 → 1 → 0`. -/
def twoCycle : Digraph (Fin 2) where
  Adj u v := u ≠ v

instance : DecidableRel twoCycle.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- The $2$-cycle is $1$-regular. -/
@[category test, AMS 5]
theorem twoCycle_regular : ∀ v : Fin 2, outDegree twoCycle v = 1 ∧ inDegree twoCycle v = 1 := by
  decide

/-- The transposition `(0 1)` describes a directed cycle of the $2$-cycle. -/
@[category test, AMS 5]
theorem swap01_isDirectedCycle : IsDirectedCycle twoCycle swap01 := by
  exact ⟨Equiv.Perm.isCycle_swap (by decide), by decide⟩

/-- The case `k = 1`: a $1$-regular digraph contains a directed cycle, namely one of the
cycles of the permutation sending each vertex to its unique out-neighbour. This is recorded
here for the $2$-cycle, which contains exactly `Nat.choose 2 2 = 1` directed cycle. -/
@[category test, AMS 5]
theorem alon_mcdiarmid_molloy_twoCycle :
    ∃ σ : Fin (Nat.choose (1 + 1) 2) → Equiv.Perm (Fin 2),
      (∀ i, IsDirectedCycle twoCycle (σ i)) ∧
      ∀ i j, i ≠ j → ArcDisjoint (σ i) (σ j) := by
  refine ⟨fun _ => swap01, fun _ => swap01_isDirectedCycle, fun i j hij => ?_⟩
  exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; simp [Nat.choose] at *; omega)) hij

end AlonMcDiarmidMolloyConjecture
