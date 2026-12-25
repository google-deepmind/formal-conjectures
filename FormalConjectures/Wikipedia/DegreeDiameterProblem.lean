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
# The degree–diameter problem

The *degree–diameter problem* asks for the largest number $n(d, k)$ of vertices in a finite simple
undirected graph of maximum degree at most $d$ and diameter at most $k$.

A breadth-first search from any vertex gives the *Moore bound*
$$n(d, k) \leq 1 + d \sum_{i=0}^{k-1} (d - 1)^i.$$
The bound is attained by the complete graphs $K_{d+1}$ (for $k = 1$) and by the odd cycles
$C_{2k+1}$ (for $d = 2$). Apart from these and the trivial case $d = 1$, the only known graphs
attaining the Moore bound are the Petersen graph ($d = 3$, $k = 2$) and the Hoffman–Singleton
graph ($d = 7$, $k = 2$); whether a Moore graph of degree $57$ and diameter $2$ exists is open.
The exact value of $n(d, k)$ is unknown for most pairs $(d, k)$.

*References:*
- [Wikipedia: Degree diameter problem](https://en.wikipedia.org/wiki/Degree_diameter_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- M. Miller and J. Širáň, *Moore graphs and beyond: A survey of the degree/diameter problem*,
  Electronic Journal of Combinatorics, Dynamic Survey DS14 (2013).
-/

@[expose] public section

open SimpleGraph

namespace DegreeDiameterProblem

/-- A graph on `Fin n` with maximum degree at most `d` and extended diameter at most `k`. The
finite simple graphs on `Fin n`, for arbitrary `n`, represent all finite simple graphs. Since the
extended diameter of a disconnected graph is `⊤`, the bound `G.ediam ≤ k` also forces `G` to be
connected. -/
def IsDegreeDiameterBounded {n : ℕ} (G : SimpleGraph (Fin n)) (d k : ℕ) : Prop :=
  (∀ v, (G.neighborSet v).ncard ≤ d) ∧ G.ediam ≤ k

/-- The largest number $n(d, k)$ of vertices of a finite simple graph with maximum degree at most
$d$ and diameter at most $k$. -/
noncomputable def degreeDiameterMax (d k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ G : SimpleGraph (Fin n), IsDegreeDiameterBounded G d k}

/-- The Moore bound $1 + d \sum_{i=0}^{k-1} (d - 1)^i$. -/
def mooreBound (d k : ℕ) : ℕ := 1 + d * ∑ i ∈ Finset.range k, (d - 1) ^ i

/-- The answer to the degree–diameter problem. -/
def degree_diameter_problem.answer : ℕ → ℕ → ℕ := sorry

/--
**The degree–diameter problem.** What is the largest number $n(d, k)$ of vertices of a finite
simple undirected graph with maximum degree at most $d$ and diameter at most $k$?
-/
@[category research open, question value, AMS 5]
theorem degree_diameter_problem (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    degreeDiameterMax d k = degree_diameter_problem.answer d k := by
  sorry

/-- Every graph of maximum degree at most $d \ge 1$ and diameter at most $k$ has at most
`mooreBound d k` vertices. -/
@[category research solved, AMS 5]
theorem degreeDiameterMax_le_moore {d k : ℕ} (hd : 1 ≤ d) :
    degreeDiameterMax d k ≤ mooreBound d k := by
  sorry

/-- For diameter $1$, the maximum order is $d + 1$, attained by $K_{d+1}$. -/
@[category research solved, AMS 5]
theorem degreeDiameterMax_one (d : ℕ) (hd : 1 ≤ d) : degreeDiameterMax d 1 = d + 1 := by
  sorry

/-- For degree $2$, the maximum order is $2k + 1$, attained by the odd cycle $C_{2k+1}$. -/
@[category research solved, AMS 5]
theorem degreeDiameterMax_two (k : ℕ) (hk : 1 ≤ k) : degreeDiameterMax 2 k = 2 * k + 1 := by
  sorry

/-- For degree $3$ and diameter $2$, the maximum order is $10$, attained by the Petersen graph. -/
@[category research solved, AMS 5]
theorem degreeDiameterMax_three_two : degreeDiameterMax 3 2 = 10 := by
  sorry

/-- The Moore bound for $d = 2$ is $2k + 1$. -/
@[category test, AMS 5]
theorem mooreBound_two (k : ℕ) : mooreBound 2 k = 2 * k + 1 := by
  simp [mooreBound]; omega

/-- The Moore bound for $d = 3$ and $k = 2$ is $10$. -/
@[category test, AMS 5]
theorem mooreBound_three_two : mooreBound 3 2 = 10 := by decide

/-- The complete graph $K_{d+1}$ has maximum degree $d$ and diameter at most $1$. -/
@[category test, AMS 5]
theorem isDegreeDiameterBounded_top (d : ℕ) :
    IsDegreeDiameterBounded (⊤ : SimpleGraph (Fin (d + 1))) d 1 := by
  refine ⟨fun v => ?_, ?_⟩
  · have hsub : ((⊤ : SimpleGraph (Fin (d + 1))).neighborSet v) = {v}ᶜ := by
      ext w; simp [ne_comm]
    rw [hsub, Set.ncard_eq_toFinset_card']
    have : ({v}ᶜ : Set (Fin (d + 1))).toFinset = (Finset.univ : Finset (Fin (d + 1))).erase v := by
      ext w; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    omega
  · rw [ediam_le_iff]
    intro u v
    by_cases h : u = v
    · subst h; simp
    · exact (edist_le (Walk.cons h Walk.nil)).trans (by simp)

end DegreeDiameterProblem
