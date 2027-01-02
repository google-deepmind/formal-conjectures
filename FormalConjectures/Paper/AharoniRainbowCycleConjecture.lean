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
# Aharoni's rainbow cycle conjecture (2017)

Let $G$ be a simple graph on $n$ vertices whose edges are coloured with $n$ colours, each
colour class having size at least $k$. Aharoni conjectured that $G$ contains a rainbow cycle
of length at most $\lceil n/k \rceil$.

The case $k = 1$ holds because every $n$-vertex graph with $n$ edges contains a cycle. The
case $k = 2$ is known. The exact bound remains open for $k = 3$. Hompe and Huynh proved the
bound up to an additive constant depending on $k$. Hao, Lei, Liu, and Xu proved the uniform
bound $n/k + 5000$.

*References:*
* R. Aharoni, rainbow cycle conjecture, 2017.
* P. Hompe and T. Huynh, *Aharoni's rainbow cycle conjecture holds up to an additive
  constant*, J. Combin. Theory Ser. B **172** (2025), 80–93.
  [arXiv:2212.05697](https://arxiv.org/abs/2212.05697)
* Y. Hao, H. Lei, J. Liu, and Z. Xu, *A uniform additive bound on rainbow girth in Aharoni's
  conjecture*, 2026. [arXiv:2611.39670](https://arxiv.org/abs/2611.39670)
-/

@[expose] public section

open Finset SimpleGraph

namespace AharoniRainbowCycleConjecture

/-- A family of pairwise disjoint edge classes of `G`, each of size at least `k`. -/
def IsLargeDisjointEdgeFamily {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Fin n → Finset (Sym2 (Fin n))) (k : ℕ) : Prop :=
  (∀ i, ∀ e ∈ E i, e ∈ G.edgeSet) ∧
    (Pairwise fun i j => Disjoint (E i) (E j)) ∧
      ∀ i, k ≤ (E i).card

/-- A cycle is rainbow for `E` if its edges lie in pairwise distinct classes of `E`. -/
def IsRainbowCycle {n : ℕ} (G : SimpleGraph (Fin n)) (E : Fin n → Finset (Sym2 (Fin n)))
    {v : Fin n} (p : G.Walk v v) : Prop :=
  p.IsCycle ∧ ∃ f : Sym2 (Fin n) → Fin n,
    (∀ e ∈ p.edges, e ∈ E (f e)) ∧ (p.edges.map f).Nodup

/--
**Aharoni's rainbow cycle conjecture (2017).**

If a simple graph on $n$ vertices has $n$ pairwise disjoint edge classes, each of size at
least $k$, then it contains a rainbow cycle of length at most $\lceil n/k \rceil$.
-/
@[category research open, AMS 5]
theorem aharoni_rainbow_cycle_conjecture {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (E : Fin n → Finset (Sym2 (Fin n)))
    (hE : IsLargeDisjointEdgeFamily G E k) :
    ∃ (v : Fin n) (p : G.Walk v v),
      IsRainbowCycle G E p ∧ p.length ≤ (n + k - 1) / k := by
  sorry

/-- Every rainbow cycle has length at least $3$. -/
@[category test, AMS 5]
theorem rainbow_cycle_length_ge_three {n : ℕ} {G : SimpleGraph (Fin n)}
    {E : Fin n → Finset (Sym2 (Fin n))} {v : Fin n} {p : G.Walk v v}
    (hp : IsRainbowCycle G E p) :
    3 ≤ p.length :=
  hp.1.isCircuit.three_le_length

/-- Every rainbow cycle on `Fin n` has length at most $n$. -/
@[category test, AMS 5]
theorem rainbow_cycle_length_le_card {n : ℕ} {G : SimpleGraph (Fin n)}
    {E : Fin n → Finset (Sym2 (Fin n))} {v : Fin n} {p : G.Walk v v}
    (hp : IsRainbowCycle G E p) :
    p.length ≤ n := by
  have hnodup : p.support.tail.Nodup := hp.1.support_nodup
  have hlen : p.support.tail.length = p.length := by
    simp [Walk.length_support]
  simpa [hlen] using hnodup.length_le_card

open scoped Classical in
/-- If $1 \le n \le 2k$, no graph on `Fin n` has $n$ pairwise disjoint edge classes of size
at least $k$. -/
@[category test, AMS 5]
theorem aharoni_vacuous_of_two_mul_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ 2 * k)
    (G : SimpleGraph (Fin n)) (E : Fin n → Finset (Sym2 (Fin n)))
    (hE : IsLargeDisjointEdgeFamily G E k) :
    False := by
  obtain ⟨hmem, hdisj, hcard⟩ := hE
  let U := univ.biUnion E
  have hU : U.card = ∑ i, (E i).card :=
    card_biUnion fun i _ j _ hij => hdisj hij
  have hge : n * k ≤ U.card := by
    have : ∑ _i : Fin n, k ≤ ∑ i, (E i).card :=
      sum_le_sum fun i _ => hcard i
    simpa [hU] using this
  have hsub : ∀ e ∈ U, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact hmem i e hi
  have hcardG : U.card ≤ G.edgeFinset.card := by
    refine card_le_card ?_
    intro e he
    simpa using hsub e he
  have htop : G.edgeFinset.card ≤ n.choose 2 := by
    simpa using card_edgeFinset_le_card_choose_two (G := G)
  have htwo : 2 * n.choose 2 = n * (n - 1) := by
    have hsum := sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))
    have hdeg : ∑ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n * (n - 1) := by
      simp [complete_graph_degree]
    have hcard : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
      simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    omega
  have hlt : n - 1 < 2 * k := by omega
  have hmul : n * (n - 1) < n * (2 * k) :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hchoose : n.choose 2 < n * k := by
    have : 2 * n.choose 2 < 2 * (n * k) := by
      calc
        2 * n.choose 2 = n * (n - 1) := htwo
        _ < n * (2 * k) := hmul
        _ = 2 * (n * k) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  omega

open scoped Classical in
/-- For $n = 3$ and $k = 1$, the three colour classes partition the edges of $K_3$ and form a
rainbow triangle. -/
@[category test, AMS 5]
theorem aharoni_three_one (G : SimpleGraph (Fin 3))
    (E : Fin 3 → Finset (Sym2 (Fin 3)))
    (hE : IsLargeDisjointEdgeFamily G E 1) :
    ∃ (v : Fin 3) (p : G.Walk v v),
      IsRainbowCycle G E p ∧ p.length ≤ (3 + 1 - 1) / 1 := by
  sorry

end AharoniRainbowCycleConjecture
