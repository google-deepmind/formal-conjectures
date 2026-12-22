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
# The Erdős–Lovász double-critical graph conjecture

A connected graph $G$ is *double-critical* (or *doubly critical*) if deleting the two endpoints
of any edge of $G$ lowers the chromatic number by exactly $2$. The complete graphs are
double-critical, since $K_t$ minus two adjacent vertices is $K_{t-2}$. In 1966 P. Erdős and
L. Lovász asked whether these are the only ones: the *double-critical graph conjecture* asserts
that every double-critical graph is complete.

The conjecture has been verified for graphs with chromatic number at most $5$; it remains open
in general.

*References:*
* [Er66] Erdős, P. (1966). "Problem 2." In *Theory of Graphs* (Proc. Colloq., Tihany, 1966),
  Academic Press, p. 361.
* [RS16] Rolek, M. and Song, Z.-X. (2017). "Double-critical graph conjecture for claw-free
  graphs." *Discrete Math.* 340, 1633--1638. [arXiv:1610.00636](https://arxiv.org/abs/1610.00636)
-/

@[expose] public section

open SimpleGraph

namespace DoubleCriticalGraphConjecture

variable {V : Type*} [Fintype V]

/-- The subgraph of $G$ induced by the vertices other than $x$ and $y$. -/
abbrev deleteTwo (G : SimpleGraph V) (x y : V) : SimpleGraph ({x, y}ᶜ : Set V) :=
  G.induce ({x, y}ᶜ : Set V)

/-- A finite graph $G$ is **double-critical** if it is connected and, for every edge $xy$ of $G$,
the chromatic number of $G - x - y$ equals the chromatic number of $G$ minus $2$. -/
def IsDoubleCritical (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y, G.Adj x y → (deleteTwo G x y).chromaticNumber + 2 = G.chromaticNumber

/-- The complete graph $K_n$ minus two distinct vertices is the complete graph on the remaining
$n - 2$ vertices. -/
@[category API, AMS 5]
theorem deleteTwo_completeGraph {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    (deleteTwo (completeGraph (Fin n)) x y).chromaticNumber = n - 2 := by
  have hcard : Fintype.card ({x, y}ᶜ : Set (Fin n)) = n - 2 := by
    rw [Fintype.card_compl_set]
    simp [hxy]
  have h2 : 2 ≤ n := by
    have := x.isLt; have := y.isLt
    have : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    omega
  rw [deleteTwo, induce_top, completeGraph_eq_top, chromaticNumber_top, hcard, ENat.natCast_sub]
  rfl

/--
**The Erdős–Lovász double-critical graph conjecture (1966).**

Every finite double-critical graph is a complete graph.
-/
@[category research open, AMS 5]
theorem double_critical_graph_conjecture (G : SimpleGraph V) (hG : IsDoubleCritical G) :
    G = completeGraph V := by
  sorry

/-- Every complete graph $K_n$ with $n \ge 1$ is connected. -/
@[category API, AMS 5]
theorem completeGraph_connected {n : ℕ} (hn : 1 ≤ n) : (completeGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [completeGraph_eq_top]
  exact connected_top

/-- Every complete graph $K_n$ is double-critical. -/
@[category test, AMS 5]
theorem isDoubleCritical_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    IsDoubleCritical (completeGraph (Fin n)) := by
  refine ⟨completeGraph_connected hn, fun x y hxy => ?_⟩
  have hne : x ≠ y := (completeGraph (Fin n)).ne_of_adj hxy
  have h2 : 2 ≤ n := by
    have := x.isLt; have := y.isLt
    have : x.val ≠ y.val := fun h => hne (Fin.ext h)
    omega
  rw [deleteTwo_completeGraph hne, completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin,
    tsub_add_cancel_of_le (by exact_mod_cast h2)]

/-- The single-vertex graph $K_1$ is double-critical. -/
@[category test, AMS 5]
theorem isDoubleCritical_completeGraph_one : IsDoubleCritical (completeGraph (Fin 1)) :=
  isDoubleCritical_completeGraph le_rfl

/-- $K_2$ minus its two vertices is the empty graph, which has chromatic number $0 = 2 - 2$. -/
@[category test, AMS 5]
theorem deleteTwo_completeGraph_two :
    (deleteTwo (completeGraph (Fin 2)) 0 1).chromaticNumber = 0 := by
  rw [deleteTwo_completeGraph (by decide : (0 : Fin 2) ≠ 1)]
  rfl

end DoubleCriticalGraphConjecture
