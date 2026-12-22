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
# Erdős Problem 993

Alavi, Malde, Schwenk, and Erdős [AMSE87] conjectured that the vertex independence sequence
$(i_0(T), i_1(T), i_2(T), \dots)$ of any finite tree or forest $T$ is unimodal, where $i_k(G)$
denotes the number of independent sets of size $k$ in $G$. In the same paper, they showed that
the independence sequence of a general graph can have any prescribed strict relative ordering
of its terms (for $k \ge 1$), and hence can be arbitrarily far from unimodal.

*References:*
- [erdosproblems.com/993](https://www.erdosproblems.com/993)
- [AMSE87] Y. Alavi, P. J. Malde, A. J. Schwenk, and P. Erdős, *The vertex independence sequence
  of a graph is not constrained*, Congr. Numer. 58 (1987), 15–23.
-/

@[expose] public section

open SimpleGraph

namespace Erdos993

/--
A sequence `a : ℕ → ℕ` is **unimodal** if there exists an index `m` such that `a` is
nondecreasing up to `m` and nonincreasing from `m` onwards:
$a_0 \le a_1 \le \cdots \le a_m \ge a_{m+1} \ge a_{m+2} \ge \cdots$.
-/
def Unimodal (a : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, (∀ k : ℕ, k < m → a k ≤ a (k + 1)) ∧ (∀ k : ℕ, m ≤ k → a (k + 1) ≤ a k)

open scoped Classical in
/--
The number $i_k(G)$ of independent sets of cardinality $k$ in a finite simple graph $G$.
-/
noncomputable def indepCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ((Finset.powersetCard k (Finset.univ : Finset V)).filter
    fun (S : Finset V) => G.IsIndepSet (S : Set V)).card

/--
**Erdős Problem 993** (Alavi–Malde–Schwenk–Erdős conjecture [AMSE87]):
The vertex independence sequence of any finite forest (acyclic simple graph) is unimodal.
-/
@[category research open, AMS 5]
theorem erdos_993 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    Unimodal (indepCount G) := by
  sorry

/--
**Erdős Problem 993 (tree variant)** [AMSE87]:
The vertex independence sequence of any finite tree is unimodal.
-/
@[category research open, AMS 5]
theorem erdos_993.variants.tree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    Unimodal (indepCount G) := by
  sorry

/-- Every finite simple graph has exactly one independent set of size $0$, namely $\emptyset$. -/
@[category test, AMS 5]
theorem indepCount_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    indepCount G 0 = 1 := by
  classical
  unfold indepCount
  have h : (Finset.powersetCard 0 (Finset.univ : Finset V)).filter
      (fun (S : Finset V) => G.IsIndepSet (S : Set V)) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.card_eq_zero, Finset.mem_singleton]
    constructor
    · exact fun hS => hS.1
    · rintro rfl
      exact ⟨rfl, by simp [SimpleGraph.isIndepSet_iff]⟩
  rw [h, Finset.card_singleton]

/-- Every singleton subset of vertices is an independent set, so $i_1(G) = |V|$. -/
@[category test, AMS 5]
theorem indepCount_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    indepCount G 1 = Fintype.card V := by
  classical
  unfold indepCount
  have h : (Finset.powersetCard 1 (Finset.univ : Finset V)).filter
      (fun (S : Finset V) => G.IsIndepSet (S : Set V)) =
      Finset.powersetCard 1 (Finset.univ : Finset V) := by
    rw [Finset.filter_eq_self]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS.2
    simp [SimpleGraph.isIndepSet_iff]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Nat.choose_one_right]

/-- In the edgeless graph on $n$ vertices, every $k$-element subset is independent, so
$i_k(\bot) = \binom{n}{k}$. -/
@[category test, AMS 5]
theorem indepCount_bot {V : Type*} [Fintype V] (k : ℕ) :
    indepCount (⊥ : SimpleGraph V) k = (Fintype.card V).choose k := by
  unfold indepCount
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  congr 1
  ext S
  simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]

/-- The edgeless graph is acyclic and its independence sequence $k \mapsto \binom{n}{k}$ is
unimodal, peaking at $\lfloor n / 2 \rfloor$. -/
@[category test, AMS 5]
theorem erdos_993_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).IsAcyclic ∧ Unimodal (indepCount (⊥ : SimpleGraph V)) := by
  refine ⟨?_, Fintype.card V / 2, ?_, ?_⟩
  · intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons h _ => exact h
  · intro k hk
    rw [indepCount_bot, indepCount_bot]
    have hmul : (Fintype.card V).choose (k + 1) * (k + 1) =
        (Fintype.card V).choose k * (Fintype.card V - k) :=
      Nat.choose_succ_right_eq (Fintype.card V) k
    have hle : k + 1 ≤ Fintype.card V - k := by omega
    nlinarith
  · intro k hk
    rw [indepCount_bot, indepCount_bot]
    by_cases hkn : k < Fintype.card V
    · have hmul : (Fintype.card V).choose (k + 1) * (k + 1) =
          (Fintype.card V).choose k * (Fintype.card V - k) :=
        Nat.choose_succ_right_eq (Fintype.card V) k
      have hle : Fintype.card V - k ≤ k + 1 := by omega
      nlinarith
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

/-- Every complete graph $K_n$ has unimodal independence sequence $(1, n, 0, 0, \dots)$. -/
@[category test, AMS 5]
theorem indepCount_top_unimodal {V : Type*} [Fintype V] :
    Unimodal (indepCount (⊤ : SimpleGraph V)) := by
  have hge2 : ∀ k, 2 ≤ k → indepCount (⊤ : SimpleGraph V) k = 0 := by
    intro k hk
    unfold indepCount
    rw [Finset.card_eq_zero]
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro hcard hI
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact hI hu hv huv huv
  by_cases h0 : Fintype.card V = 0
  · refine ⟨0, by intro k hk; omega, ?_⟩
    intro k _
    cases k with
    | zero => rw [indepCount_zero, indepCount_one, h0]; omega
    | succ k' => rw [hge2 (k' + 2) (by omega)]; exact Nat.zero_le _
  · refine ⟨1, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [indepCount_zero, indepCount_one]
      omega
    · intro k hk
      rw [hge2 (k + 1) (by omega)]
      exact Nat.zero_le _

end Erdos993
