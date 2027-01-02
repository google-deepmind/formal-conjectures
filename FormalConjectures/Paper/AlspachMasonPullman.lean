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
# The Alspach–Mason–Pullman conjecture on path decompositions of even tournaments

The *path number* of a digraph is the minimum number of directed paths whose arc sets partition
its arcs. In any decomposition of a digraph into directed paths, at least
$\max\{0, d^+(v) - d^-(v)\}$ paths must start at each vertex `v`, so the path number is at
least $\sum_v \max\{0, d^+(v) - d^-(v)\}$.

Alspach, Mason and Pullman conjectured in 1976 that every tournament on an even number of
vertices can be decomposed into exactly $\sum_v \max\{0, d^+(v) - d^-(v)\}$ directed paths.
The hypothesis that the order is even is necessary: a regular tournament of odd order has
$d^+(v) = d^-(v)$ for every `v`, so the sum is $0$, yet it has arcs. The conjecture is known for
sufficiently large tournaments by work of Girão, Granet, Kühn, Lo and Osthus, but remains open
in general.

*References:*
* [Open Problem Garden] *Decomposing an even tournament in directed paths*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/decomposing_an_even_tournament_in_directed_paths)
* [AMP76] Alspach, B., Mason, D. W. and Pullman, N. J. (1976). "Path numbers of tournaments."
  *Journal of Combinatorial Theory, Series B* 20, 222–228.
* [GGKLO20] Girão, A., Granet, B., Kühn, D., Lo, A. and Osthus, D. "Path decompositions of
  tournaments." [arXiv:2010.14158](https://arxiv.org/abs/2010.14158)
-/

@[expose] public section

namespace AlspachMasonPullmanConjecture

/-- The outdegree of `v` in a finite digraph. -/
def outDegree {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun w => D.Adj v w).card

/-- The indegree of `v` in a finite digraph. -/
def inDegree {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun w => D.Adj w v).card

/-- A list of vertices is a **directed path** of `D` if it is nonempty, has no repeated
vertex, and consecutive vertices are joined by an arc. -/
def IsDirectedPath {V : Type*} (D : Digraph V) (p : List V) : Prop :=
  2 ≤ p.length ∧ p.Nodup ∧ p.IsChain D.Adj

/-- The arcs traversed by a list of vertices. -/
def pathArcs {V : Type*} (p : List V) : List (V × V) :=
  p.zip p.tail

/--
**The Alspach–Mason–Pullman conjecture** (1976).

Every tournament on an even number of vertices can be decomposed into
$\sum_v \max\{0, d^+(v) - d^-(v)\}$ directed paths.
-/
@[category research open, AMS 5]
theorem alspach_mason_pullman_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      D.IsTournament → Even (Fintype.card V) →
      ∃ ps : List (List V),
        (∀ p ∈ ps, IsDirectedPath D p) ∧
        (∀ u v, D.Adj u v → (ps.map pathArcs).flatten.count (u, v) = 1) ∧
        (∀ u v, ¬ D.Adj u v → (u, v) ∉ (ps.map pathArcs).flatten) ∧
        ps.length = ∑ v, (outDegree D v - inDegree D v) := by
  sorry

/-- The transitive tournament `0 → 1` on `Fin 2`. -/
def trans2 : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

instance : DecidableRel trans2.Adj := fun u v => inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- `trans2` is a tournament. -/
@[category test, AMS 5]
theorem trans2_isTournament : trans2.IsTournament := by
  constructor
  · decide
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [trans2]

/-- The even tournament `trans2` decomposes into its single arc, and
$\sum_v \max\{0, d^+(v) - d^-(v)\} = 1$. -/
@[category test, AMS 5]
theorem alspach_mason_pullman_trans2 :
    ∃ ps : List (List (Fin 2)),
      (∀ p ∈ ps, IsDirectedPath trans2 p) ∧
      (∀ u v, trans2.Adj u v → (ps.map pathArcs).flatten.count (u, v) = 1) ∧
      (∀ u v, ¬ trans2.Adj u v → (u, v) ∉ (ps.map pathArcs).flatten) ∧
      ps.length = ∑ v, (outDegree trans2 v - inDegree trans2 v) := by
  refine ⟨[[0, 1]], ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by simp, by decide, by simp [trans2]⟩
  · intro u v h
    obtain ⟨rfl, rfl⟩ := h
    decide
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [trans2, pathArcs]
  · decide

end AlspachMasonPullmanConjecture
