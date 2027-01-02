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
# Häggkvist's conjecture on 2-connected regular bipartite graphs

*References:*
- [Ha76] R. Häggkvist, *Unsolved problem*, in: Proceedings of the Fifth Hungarian Combinatorial
  Colloquium, Keszthely (1976).
- [JL94] B. Jackson and H. Li, *Hamilton cycles in 2-connected regular bipartite graphs*,
  J. Combin. Theory Ser. B **62** (1994), 236–258.
  [doi:10.1006/jctb.1994.1067](https://doi.org/10.1006/jctb.1994.1067)
-/

@[expose] public section

open SimpleGraph

namespace HaggkvistBipartiteConjecture

/-- **Häggkvist's conjecture** [Ha76]:
Every $2$-connected $k$-regular bipartite graph on at most $6k$ vertices is Hamiltonian. -/
@[category research open, AMS 5]
theorem haggkvist_bipartite_conjecture {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.IsKConnected 2) (hreg : G.IsRegularOfDegree k)
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 6 * k) :
    G.IsHamiltonian := by
  sorry

/-- The complete bipartite graph $K_{k, k}$ is bipartite. -/
@[category test, AMS 5]
theorem completeBipartiteGraph_isBipartite (k : ℕ) :
    (completeBipartiteGraph (Fin k) (Fin k)).IsBipartite := by
  refine ⟨⟨fun v ↦ match v with | Sum.inl _ => 0 | Sum.inr _ => 1, ?_⟩⟩
  rintro (a | a) (b | b) h <;> simp [completeBipartiteGraph] at h ⊢

/-- The complete bipartite graph $K_{k, k}$ is $k$-regular. -/
@[category test, AMS 5]
theorem completeBipartiteGraph_isRegularOfDegree (k : ℕ) :
    letI : DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj := Classical.decRel _
    (completeBipartiteGraph (Fin k) (Fin k)).IsRegularOfDegree k := by
  classical
  intro v
  cases v with
  | inl a =>
    have hset : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (Sum.inl a) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x <;> simp [completeBipartiteGraph]
    rw [SimpleGraph.degree, hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | inr b =>
    have hset : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (Sum.inr b) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x <;> simp [completeBipartiteGraph]
    rw [SimpleGraph.degree, hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The complete bipartite graph $K_{k, k}$ has $2k \le 6k$ vertices. -/
@[category test, AMS 5]
theorem completeBipartiteGraph_card_le (k : ℕ) :
    Fintype.card (Fin k ⊕ Fin k) ≤ 6 * k := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- For $k \ge 2$, the complete bipartite graph $K_{k, k}$ is $2$-connected. -/
@[category test, AMS 5]
theorem completeBipartiteGraph_isKConnected {k : ℕ} (hk : 2 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).IsKConnected 2 := by
  constructor
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · intro S hS
    have hS1 : S.card ≤ 1 := by omega
    have hexL : ∃ a : Fin k, Sum.inl a ∉ S := by
      by_contra h
      push Not at h
      have hsub : Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ S := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact h a
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hexR : ∃ b : Fin k, Sum.inr b ∉ S := by
      by_contra h
      push Not at h
      have hsub : Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ S := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩
        exact h b
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rcases hexL with ⟨a₀, ha₀⟩
    rcases hexR with ⟨b₀, hb₀⟩
    have hnonempty : Nonempty {v : Fin k ⊕ Fin k // v ∉ S} := ⟨⟨Sum.inl a₀, ha₀⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have hadj : ∀ (x : Fin k) (hx : Sum.inl x ∉ S) (y : Fin k) (hy : Sum.inr y ∉ S),
        ((completeBipartiteGraph (Fin k) (Fin k)).induce {w | w ∉ S}).Adj
          ⟨Sum.inl x, hx⟩ ⟨Sum.inr y, hy⟩ := by
      intro x _ y _
      simp [completeBipartiteGraph]
    rcases u with ⟨u | u, hu⟩ <;> rcases v with ⟨v | v, hv⟩
    · exact (SimpleGraph.Adj.reachable (hadj u hu b₀ hb₀)).trans
        (SimpleGraph.Adj.reachable (hadj v hv b₀ hb₀)).symm
    · exact SimpleGraph.Adj.reachable (hadj u hu v hv)
    · exact (SimpleGraph.Adj.reachable (hadj v hv u hu)).symm
    · exact (SimpleGraph.Adj.reachable (hadj a₀ ha₀ u hu)).symm.trans
        (SimpleGraph.Adj.reachable (hadj a₀ ha₀ v hv))

/-- The $4$-cycle $K_{2, 2}$ is Hamiltonian, verifying the $k = 2$ case of the conjecture for
$K_{2, 2}$. -/
@[category test, AMS 5]
theorem completeBipartiteGraph_two_isHamiltonian :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsHamiltonian := by
  intro _
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have e01 : G.Adj (Sum.inl 0) (Sum.inr 0) := by simp [G, completeBipartiteGraph]
  have e12 : G.Adj (Sum.inr 0) (Sum.inl 1) := by simp [G, completeBipartiteGraph]
  have e23 : G.Adj (Sum.inl 1) (Sum.inr 1) := by simp [G, completeBipartiteGraph]
  have e30 : G.Adj (Sum.inr 1) (Sum.inl 0) := by simp [G, completeBipartiteGraph]
  let p : G.Walk (Sum.inl 0) (Sum.inl 0) :=
    Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e30 Walk.nil)))
  refine ⟨Sum.inl 0, p, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨⟨⟨?edges⟩, ?ne_nil⟩, ?nodup⟩
    case edges => simp [p, Walk.edges]
    case ne_nil => simp [p]
    case nodup => simp [p, Walk.support]
  · intro v
    have htail : p.tail.support = [Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 0] := rfl
    rw [htail]
    fin_cases v <;> decide

end HaggkvistBipartiteConjecture
