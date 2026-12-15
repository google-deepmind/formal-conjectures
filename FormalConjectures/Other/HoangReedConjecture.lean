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
# The Hoàng–Reed conjecture

Hoàng and Reed [HR87] conjectured that every digraph with minimum out-degree at least $k$
contains $k$ directed cycles $C_1, \dots, C_k$ such that each $C_j$ meets
$C_1 \cup \dots \cup C_{j-1}$ in at most one vertex. The conjecture would imply the
Caccetta–Häggkvist conjecture. The case $k = 2$ follows from work of Thomassen [Th85], the case
$k = 3$ was proved by Welhan [We10], and the conjecture holds for tournaments [HTY08].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/hoand_reed_conjecture)
* [HR87] Hoàng, C. T. and Reed, B. (1987). "A note on short cycles in digraphs."
  *Discrete Math.* 66, pp. 103--107.
* [Th85] Thomassen, C. (1985). "The 2-linkage problem for acyclic digraphs."
  *Discrete Math.* 55, pp. 73--87.
* [HTY08] Havet, F., Thomassé, S. and Yeo, A. (2008). "Hoàng–Reed conjecture holds for
  tournaments." *Discrete Math.* 308, pp. 3412--3415.
* [We10] Welhan, M. (2010). "The Hoàng–Reed conjecture for $\delta^+ = 3$."
  *Discrete Math.* 310, pp. 1932--1939.
-/

@[expose] public section

namespace HoangReedConjecture

open Digraph

/-- `σ 0, …, σ (k - 1)` are directed cycles of `G` such that each cycle `σ j` meets the union of
the earlier cycles `σ i`, `i < j`, in at most one vertex. -/
def IsHoangReedSequence {V : Type*} (G : Digraph V) {k : ℕ} (σ : Fin k → Equiv.Perm V) :
    Prop :=
  (∀ i, G.IsDirectedCycle (σ i)) ∧ ∀ j, {v | σ j v ≠ v ∧ ∃ i < j, σ i v ≠ v}.Subsingleton

/--
**The Hoàng–Reed conjecture** [HR87].

Every finite digraph in which every vertex has out-degree at least $k$ contains $k$ directed
cycles $C_1, \dots, C_k$ such that $C_j$ meets $C_1 \cup \dots \cup C_{j-1}$ in at most one
vertex, for $2 \le j \le k$.

Conventions:
* Digraphs are loopless: a loop is not a directed cycle, but it would count towards the
  out-degree. Pairs of opposite arcs are allowed, and a $2$-cycle $u \to v \to u$ is a directed
  cycle.
* The vertex type is nonempty, since otherwise the degree condition holds vacuously.
-/
@[category research open, AMS 5]
theorem hoang_reed_conjecture :
    ∀ (k : ℕ) {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ {w | G.Adj v w}.ncard) →
      ∃ σ : Fin k → Equiv.Perm V, IsHoangReedSequence G σ := by
  sorry

/--
**The case $k = 2$** [Th85]: every finite digraph with minimum out-degree at least $2$ contains
two directed cycles that share at most one vertex.

The statement is restricted to oriented graphs (no loops and no $2$-cycles). This is a special
case of the result of [Th85] whichever convention on $2$-cycles is used.
-/
@[category research solved, AMS 5]
theorem hoang_reed_conjecture.variants.two :
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ u v, G.Adj u v → ¬ G.Adj v u) → (∀ v, 2 ≤ {w | G.Adj v w}.ncard) →
      ∃ σ : Fin 2 → Equiv.Perm V, IsHoangReedSequence G σ := by
  sorry

/--
**The case $k = 3$** [We10]: every finite digraph with minimum out-degree at least $3$ contains
a Hoàng–Reed sequence of three directed cycles.

The statement is restricted to oriented graphs (no loops and no $2$-cycles). This is a special
case of the result of [We10] whichever convention on $2$-cycles is used.
-/
@[category research solved, AMS 5]
theorem hoang_reed_conjecture.variants.three :
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ u v, G.Adj u v → ¬ G.Adj v u) → (∀ v, 3 ≤ {w | G.Adj v w}.ncard) →
      ∃ σ : Fin 3 → Equiv.Perm V, IsHoangReedSequence G σ := by
  sorry

/--
**Tournaments** [HTY08]: every finite tournament with minimum out-degree at least $k$ contains
a Hoàng–Reed sequence of $k$ directed cycles (in fact of directed triangles).
-/
@[category research solved, AMS 5]
theorem hoang_reed_conjecture.variants.tournament :
    ∀ (k : ℕ) {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      G.IsTournament → (∀ v, k ≤ {w | G.Adj v w}.ncard) →
      ∃ σ : Fin k → Equiv.Perm V, IsHoangReedSequence G σ := by
  sorry

/-- The cycles of a Hoàng–Reed sequence are pairwise distinct: a repeated cycle would meet the
earlier cycles in all of its vertices, and a directed cycle has at least two vertices. -/
@[category API, AMS 5]
theorem IsHoangReedSequence.injective {V : Type*} {G : Digraph V} {k : ℕ}
    {σ : Fin k → Equiv.Perm V} (h : IsHoangReedSequence G σ) : Function.Injective σ := by
  have key : ∀ i j, i < j → σ i = σ j → False := by
    intro i j hij heq
    obtain ⟨x, hx, -⟩ := (h.1 j).1
    have hx' : σ j (σ j x) ≠ σ j x := fun e => hx ((σ j).injective e)
    have hmem : ∀ y, σ j y ≠ y → y ∈ {v | σ j v ≠ v ∧ ∃ i < j, σ i v ≠ v} :=
      fun y hy => ⟨hy, i, hij, by rwa [heq]⟩
    exact hx (h.2 j (hmem _ hx') (hmem _ hx))
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i j hlt heq
  · exact key j i hlt heq.symm

end HoangReedConjecture
