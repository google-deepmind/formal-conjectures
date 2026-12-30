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
# The Enomoto–Ota conjecture

*References:*
- [EnOt00] H. Enomoto and K. Ota, *Partitions of a graph into paths with prescribed endvertices
  and lengths*, J. Graph Theory **34** (2000), no. 2, 163–169.
  [doi:10.1002/1097-0118(200006)34:2<163::AID-JGT5>3.0.CO;2-K](https://doi.org/10.1002/1097-0118(200006)34:2<163::AID-JGT5>3.0.CO;2-K)
- [CHMS14] V. Coll, A. Halperin, C. Magnant, and P. Salehi Nowbandegani,
  *Enomoto and Ota's conjecture holds for large graphs*, Graphs Combin. **34** (2018), no. 6,
  1619–1635; arXiv:1408.0408 (2014).
  [doi:10.1007/s00373-018-1956-y](https://doi.org/10.1007/s00373-018-1956-y),
  [arXiv:1408.0408](https://arxiv.org/abs/1408.0408)
- [Or60] O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly **67** (1960), 55.
-/

@[expose] public section

open Filter SimpleGraph

namespace EnomotoOtaConjecture

/--
A finite simple graph `G` satisfies the **Ore degree-sum condition** `σ₂(G) ≥ b` if every pair
of distinct non-adjacent vertices has degree sum at least `b`.
-/
def OreDegreeCondition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → b ≤ G.degree u + G.degree v

/--
A family of vertex sequences `p : (i : Fin k) → Fin (m i) → V` is an **endvertex path partition**
of `G` with prescribed start vertices `v : Fin k → V` and positive orders `m : Fin k → ℕ` if:
1. each sequence starts at `v i`,
2. consecutive vertices in each sequence are adjacent in `G`, and
3. the combined map `(i, j) ↦ p i j` is a bijection onto `V` (so the sequences form `k`
   vertex-disjoint simple paths partitioning `V`).
-/
def IsEndvertexPathPartition {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) : Prop :=
  (∀ i, p i ⟨0, hm i⟩ = v i) ∧
  (∀ i (j : ℕ) (hj : j + 1 < m i),
    G.Adj (p i ⟨j, Nat.lt_of_succ_lt hj⟩) (p i ⟨j + 1, hj⟩)) ∧
  Function.Bijective (fun x : Σ i : Fin k, Fin (m i) => p x.1 x.2)

/--
**The Enomoto–Ota conjecture (2000).**

Let $G$ be a finite simple graph on $n$ vertices satisfying $\sigma_2(G) \ge n + k - 1$ for an
integer $k \ge 1$. Then for any $k$ distinct vertices $v_1, \dots, v_k$ of $G$ and any positive
integers $m_1, \dots, m_k$ with $\sum_{i=1}^k m_i = n$, there exists a partition of $V(G)$ into
$k$ vertex-disjoint paths $P_1, \dots, P_k$ such that each $P_i$ has $m_i$ vertices and has $v_i$
as an endvertex.

*Reference:* [EnOt00].
-/
@[category research open, AMS 5]
theorem enomoto_ota_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k : ℕ), 1 ≤ k →
      ∀ (v : Fin k → V), Function.Injective v →
      ∀ (m : Fin k → ℕ) (hm : ∀ i, 0 < m i),
        (∑ i, m i = Fintype.card V) →
        OreDegreeCondition G (Fintype.card V + k - 1) →
        ∃ p : (i : Fin k) → Fin (m i) → V,
          IsEndvertexPathPartition G v m hm p := by
  sorry

/--
**Asymptotic resolution (Coll–Halperin–Magnant–Salehi Nowbandegani, 2014):** For every fixed
$k \ge 1$, the Enomoto–Ota conjecture holds for all sufficiently large graphs.

*Reference:* [CHMS14].
-/
@[category research solved, AMS 5]
theorem enomoto_ota_conjecture.variants.large_n :
    ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ n : ℕ in atTop,
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (v : Fin k → Fin n), Function.Injective v →
        ∀ (m : Fin k → ℕ) (hm : ∀ i, 0 < m i),
          (∑ i, m i = n) →
          OreDegreeCondition G (n + k - 1) →
          ∃ p : (i : Fin k) → Fin (m i) → Fin n,
            IsEndvertexPathPartition G v m hm p := by
  sorry

/--
**The $k = 1$ case (Ore 1960):** Every graph on $n \ge 1$ vertices with $\sigma_2(G) \ge n$
admits a Hamiltonian path starting at any prescribed vertex.

*Reference:* [Or60].

An unconditional pure-Mathlib Lean 4 proof (verified against Lean 4.35.0, NanoDa, and `con-ron`
with `lake comparator`) is available in
`https://github.com/Magicalliuning/ore-hamiltonian-path-enomoto-ota-lean` (commit `aa45fe7`).
-/
@[category research solved, AMS 5]
theorem enomoto_ota_conjecture.variants.k_eq_one :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p := by
  sorry

/-- Every complete graph vacuously satisfies `OreDegreeCondition ⊤ b` for any bound `b`. -/
@[category API, AMS 5]
theorem oreDegreeCondition_top {V : Type*} [Fintype V] [DecidableEq V] (b : ℕ) :
    OreDegreeCondition (⊤ : SimpleGraph V) b := by
  intro u v huv hnot
  exact absurd huv hnot

/-- Any endvertex path partition forces the path orders to sum to `Fintype.card V`. -/
@[category API, AMS 5]
theorem sum_eq_card_of_isEndvertexPathPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) (hp : IsEndvertexPathPartition G v m hm p) :
    ∑ i, m i = Fintype.card V := by
  have heq := Fintype.card_of_bijective hp.2.2
  simpa using heq

/--
When every prescribed path has order `1` (so `k = |V|`), every graph trivially admits an
endvertex path partition consisting of single-vertex paths.
-/
@[category test, AMS 5]
theorem exists_endvertexPathPartition_all_ones {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) (hv : Function.Injective v)
    (hk : k = Fintype.card V) :
    ∃ p : (i : Fin k) → Fin 1 → V,
      IsEndvertexPathPartition G v (fun _ => 1) (fun _ => Nat.zero_lt_one) p := by
  refine ⟨fun i _ => v i, fun _ => rfl, fun _ j hj => by dsimp at hj; omega, ?_⟩
  have hbij_v : Function.Bijective v := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hv, by simpa using hk⟩
  constructor
  · intro x y hxy
    have hi : x.1 = y.1 := hv hxy
    cases x; cases y
    simp only at hi
    subst hi
    congr
    exact Subsingleton.elim _ _
  · intro u
    obtain ⟨i, rfl⟩ := hbij_v.2 u
    exact ⟨⟨i, 0⟩, rfl⟩

/--
For `n = 2` and `k = 1`, the Ore degree-sum condition `σ₂(G) ≥ 2` forces the two vertices
to be adjacent, yielding a Hamiltonian path of order `2` from any prescribed vertex.
-/
@[category test, AMS 5]
theorem exists_endvertexPathPartition_two_one (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj]
    (v : Fin 1 → Fin 2) (hore : OreDegreeCondition G 2) :
    ∃ p : (i : Fin 1) → Fin 2 → Fin 2,
      IsEndvertexPathPartition G v (fun _ => 2) (fun _ => by decide) p := by
  -- The two vertices of `Fin 2` are distinct and exhaust `Fin 2`.
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
  -- If they were not adjacent, both would have degree `0`, contradicting the Ore condition.
  have hadj : G.Adj 0 1 := by
    by_contra hnot
    have hdeg : ∀ w : Fin 2, G.degree w = 0 := fun w => by
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      rcases hall w with rfl | rfl <;> rcases hall u with rfl | rfl
      · exact G.ne_of_adj hu rfl
      · exact hnot hu
      · exact hnot hu.symm
      · exact G.ne_of_adj hu rfl
    have := hore hne hnot
    rw [hdeg, hdeg] at this
    omega
  -- Send the prescribed start vertex to position `0` and the other vertex to position `1`.
  refine ⟨fun _ k => if k = 0 then v 0 else v 0 + 1, fun i => ?_, ?_, ?_, ?_⟩
  · simp [Subsingleton.elim i 0]
  · intro i k hk
    obtain rfl : k = 0 := by dsimp at hk; omega
    rcases hall (v 0) with h | h <;> simp [h, hadj, hadj.symm]
  · rintro ⟨i, k⟩ ⟨i', k'⟩ h
    obtain rfl : i = i' := Subsingleton.elim _ _
    fin_cases k <;> fin_cases k' <;>
      rcases hall (v 0) with h0 | h0 <;> simp_all
  · intro u
    by_cases hu : u = v 0
    · exact ⟨⟨0, 0⟩, by simp [hu]⟩
    · refine ⟨⟨0, 1⟩, ?_⟩
      rcases hall u with h | h <;> rcases hall (v 0) with h0 | h0 <;> simp_all

end EnomotoOtaConjecture
