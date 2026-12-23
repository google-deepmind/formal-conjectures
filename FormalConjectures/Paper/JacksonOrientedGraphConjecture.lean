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
# Jackson's conjecture on regular oriented graphs (1981)

An *oriented graph* is a directed graph obtained by orienting each edge of a simple undirected
graph (equivalently, a directed graph with no self-loops and no pairs of opposite arcs). It is
*$d$-regular* if every vertex has out-degree $d$ and in-degree $d$.

In 1981, Bill Jackson conjectured that for every $d > 2$, every $d$-regular oriented graph on
$n \le 4d + 1$ vertices contains a directed Hamiltonian cycle (see Conjecture 1.1 of [LPY25]).
For $d = 2$ the bound fails (there is a $2$-regular non-Hamiltonian oriented graph on $7$
vertices). The bound $4d + 1$ is sharp for every $d \ge 1$, as shown by the disjoint union of two
regular tournaments on $2d + 1$ vertices each. Lo, Patel, and Yıldız (2025) proved the conjecture
for all sufficiently large $n$, while the general conjecture for all $n$ remains open.

*References:*
* [Ja81] Jackson, B. (1981). "Long paths and cycles in oriented graphs."
  *J. Graph Theory* 5(2), pp. 145--157.
* [LPY25] Lo, A., Patel, V. and Yıldız, M. A. (2025). "Cycle Partitions in Dense Regular Digraphs
  and Oriented Graphs." Conjecture 1.1,
  [arXiv:2309.11677](https://arxiv.org/html/2309.11677).
-/

@[expose] public section

open Finset Digraph

namespace JacksonOrientedGraphConjecture

variable {V : Type*}

/-- A finite directed graph is `d`-regular if every vertex has out-degree `d` and in-degree
`d`. -/
def IsRegular [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (d : ℕ) : Prop :=
  ∀ v, D.outDegree v = d ∧ D.inDegree v = d

/-- A finite directed graph is **Hamiltonian** if it admits a directed Hamiltonian cycle visiting
every vertex once. -/
def IsHamiltonian [Fintype V] (D : Digraph V) : Prop :=
  ∃ (hn : 0 < Fintype.card V) (f : Fin (Fintype.card V) ≃ V),
    ∀ i : Fin (Fintype.card V), D.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ hn⟩)

/--
**Jackson's conjecture on regular oriented graphs (1981).**

For every $d > 2$, every nonempty $d$-regular oriented graph on $n \le 4d + 1$ vertices is
Hamiltonian (Conjecture 1.1 of Lo–Patel–Yıldız).
-/
@[category research open, AMS 5]
theorem jackson_oriented_graph_conjecture :
    ∀ {V : Type} [Fintype V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj] (d : ℕ),
      2 < d → D.IsOriented → IsRegular D d →
      Fintype.card V ≤ 4 * d + 1 → IsHamiltonian D := by
  sorry

/-- Every nonempty `d`-regular oriented graph has at least `2 * d + 1` vertices, since for any
vertex `v`, the sets `{v}`, `N⁺(v)`, and `N⁻(v)` are pairwise disjoint. -/
@[category API, AMS 5]
theorem card_ge_two_mul_add_one [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] (d : ℕ)
    (hori : D.IsOriented) (hreg : IsRegular D d) :
    2 * d + 1 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv_out : v ∉ D.outNeighbors v := by
    simp only [outNeighbors, mem_filter, mem_univ, true_and]
    exact hori.1 v
  have hv_in : v ∉ D.inNeighbors v := by
    simp only [inNeighbors, mem_filter, mem_univ, true_and]
    exact hori.1 v
  have hdisj : Disjoint (D.outNeighbors v) (D.inNeighbors v) := by
    rw [disjoint_left]
    intro w hw_out hw_in
    simp only [outNeighbors, inNeighbors, mem_filter, mem_univ, true_and] at hw_out hw_in
    exact hori.2 v w hw_out hw_in
  have hdisj_v : Disjoint ({v} : Finset V) (D.outNeighbors v ∪ D.inNeighbors v) := by
    rw [disjoint_singleton_left, mem_union]
    exact not_or.mpr ⟨hv_out, hv_in⟩
  have hsub : ({v} ∪ (D.outNeighbors v ∪ D.inNeighbors v)).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hdisj_v, card_union_of_disjoint hdisj, card_singleton] at hsub
  have h1 : (D.outNeighbors v).card = d := (hreg v).1
  have h2 : (D.inNeighbors v).card = d := (hreg v).2
  omega

/-- Concrete sanity check: the directed 3-cycle is a 1-regular oriented graph on 3 vertices and is
Hamiltonian. -/
@[category test, AMS 5]
theorem jackson_oriented_graph_conjecture.variants.cycle_three :
    let D : Digraph (Fin 3) := ⟨fun i j => j.val = (i.val + 1) % 3⟩
    D.IsOriented ∧ IsRegular D 1 ∧ IsHamiltonian D := by
  refine ⟨⟨fun v => by fin_cases v <;> decide, fun u v huv hvu => by
    fin_cases u <;> fin_cases v <;> simp_all⟩, ?_, ?_⟩
  · intro v
    fin_cases v <;> exact ⟨by decide, by decide⟩
  · refine ⟨by decide, Equiv.cast (by simp), fun i => ?_⟩
    fin_cases i <;> decide

/-- Concrete sanity check: the directed 5-cycle is a 1-regular oriented graph on 5 = 4(1) + 1
vertices and is Hamiltonian. -/
@[category test, AMS 5]
theorem jackson_oriented_graph_conjecture.variants.cycle_five :
    let D : Digraph (Fin 5) := ⟨fun i j => j.val = (i.val + 1) % 5⟩
    D.IsOriented ∧ IsRegular D 1 ∧ IsHamiltonian D := by
  refine ⟨⟨fun v => by fin_cases v <;> decide, fun u v huv hvu => by
    fin_cases u <;> fin_cases v <;> simp_all⟩, ?_, ?_⟩
  · intro v
    fin_cases v <;> exact ⟨by decide, by decide⟩
  · refine ⟨by decide, Equiv.cast (by simp), fun i => ?_⟩
    fin_cases i <;> decide

/-- **Sharpness of the `4d + 1` bound for every `d ≥ 1`.**

The disjoint union of two circulant regular tournaments on `2d + 1` vertices is a `d`-regular
oriented graph on `4d + 2` vertices that is not Hamiltonian. -/
@[category research solved, AMS 5]
theorem jackson_oriented_graph_conjecture.variants.sharpness (d : ℕ) (hd : 1 ≤ d) :
    ∃ (D : Digraph (Fin (2 * d + 1) ⊕ Fin (2 * d + 1))) (_ : DecidableRel D.Adj),
      D.IsOriented ∧ IsRegular D d ∧
      Fintype.card (Fin (2 * d + 1) ⊕ Fin (2 * d + 1)) = 4 * d + 2 ∧ ¬ IsHamiltonian D := by
  sorry

end JacksonOrientedGraphConjecture
