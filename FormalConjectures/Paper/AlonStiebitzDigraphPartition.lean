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
# The Alon–Stiebitz digraph partition conjecture

In 1996, M. Stiebitz proved Thomassen's conjecture for undirected graphs: every finite graph
with minimum degree at least $s + t + 1$ can be partitioned into two nonempty induced subgraphs
of minimum degrees at least $s$ and $t$, respectively. The directed analogue—posed independently
by Stiebitz (1995) and Alon (1996, 2006)—asks whether for all integers $s, t \ge 1$ there exists
a finite threshold $F(s, t)$ such that every finite loopless directed graph with minimum
out-degree at least $F(s, t)$ admits a vertex partition $V = A \sqcup B$ into nonempty parts
whose induced subdigraphs have minimum out-degree at least $s$ and $t$, respectively.

Thomassen (1983) settled the case $s = t = 1$ (with $F(1, 1) = 3$), while Alon (1984, 1996)
showed that $F(s, t) = s + t + 1$ does not suffice in general for directed graphs. Christoph,
Petrova, and Steiner [CPS25, Problem 1 and Theorem 2] reduced the existence of $F(s, t)$ for all
$s, t \ge 1$ to the single open case $s = t = 2$.

*References:*
* [St95] Stiebitz, M. (1995). "Problem 266." *Discrete Math.* 142, p. 299.
* [St96] Stiebitz, M. (1996). "Decomposing graphs under degree constraints."
  *J. Graph Theory* 23(3), pp. 321--324.
* [Al96] Alon, N. (1996). "Disjoint directed cycles."
  *J. Combin. Theory Ser. B* 68(2), pp. 167--178.
* [Al06] Alon, N. (2006). "Splitting digraphs."
  *Combin. Probab. Comput.* 15(6), pp. 933--937.
* [Th83] Thomassen, C. (1983). "Disjoint cycles in digraphs."
  *Combinatorica* 3, pp. 393--396.
* [CPS25] Christoph, M., Petrova, K. and Steiner, R. (2025). "A note on digraph splitting."
  *Combin. Probab. Comput.*, [doi:10.1017/S0963548325000045](https://doi.org/10.1017/S0963548325000045).
* [OPG] [Open Problem Garden: Splitting a digraph with minimum outdegree constraints](https://www.openproblemgarden.org/op/splitting_a_digraph_with_minimum_outdegree_constraints)
-/

@[expose] public section

open Digraph

namespace AlonStiebitzDigraphPartition

/-- **The Alon–Stiebitz digraph partition problem.**
Does there exist, for all integers $s, t \ge 1$, a threshold $F \in \mathbb{N}$ such that every
finite loopless digraph with minimum out-degree at least $F$ can be partitioned into two nonempty
induced subdigraphs with minimum out-degrees at least $s$ and $t$, respectively? -/
@[category research open, question, AMS 5]
theorem alon_stiebitz_digraph_partition_conjecture :
    ∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
      ∃ F : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
        (D : Digraph V) [DecidableRel D.Adj],
        (∀ v, ¬ D.Adj v v) → D.HasMinOutDegree F → D.HasOutDegreePartition s t := by
  sorry

/-- **The $s = t = 2$ case of the Alon–Stiebitz problem.**
Does there exist $F \in \mathbb{N}$ such that every finite loopless digraph with minimum
out-degree at least $F$ can be partitioned into two nonempty induced subdigraphs each having
minimum out-degree at least $2$? -/
@[category research open, question, AMS 5]
theorem alon_stiebitz_digraph_partition_conjecture.variants.two_two :
    ∃ F : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) → D.HasMinOutDegree F → D.HasOutDegreePartition 2 2 := by
  sorry

/-- The complete loopless digraph on `s + t + 2` vertices has minimum out-degree `s + t + 1`
and admits an `(s, t)`-out-degree partition. -/
@[category test, AMS 5]
theorem completeLoopless_hasOutDegreePartition (s t : ℕ) :
    (completeLoopless (Fin (s + t + 2))).HasMinOutDegree (s + t + 1) ∧
    (completeLoopless (Fin (s + t + 2))).HasOutDegreePartition s t := by
  constructor
  · refine ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, fun v _ => ?_⟩
    rw [completeLoopless_outDegreeIn (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  · let A : Finset (Fin (s + t + 2)) := Finset.univ.filter fun x => x.val < s + 1
    let B : Finset (Fin (s + t + 2)) := Finset.univ.filter fun x => ¬ (x.val < s + 1)
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hAcard : A.card = s + 1 := by
      have hbij : A.card = (Finset.range (s + 1)).card := by
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_range.mpr hx
        · intro x₁ _ x₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp [A]; omega
      rw [hbij, Finset.card_range]
    have hBcard : B.card = t + 1 := by
      have hsum : A.card + B.card = (Finset.univ : Finset (Fin (s + t + 2))).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hAcard, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    refine ⟨A, B, hdisj, hunion, ?_, ?_⟩
    · refine ⟨Finset.card_pos.mp (by omega), fun v hv => ?_⟩
      rw [completeLoopless_outDegreeIn hv, hAcard]
      omega
    · refine ⟨Finset.card_pos.mp (by omega), fun v hv => ?_⟩
      rw [completeLoopless_outDegreeIn hv, hBcard]
      omega

/-- The complete loopless digraph on `s + t + 1` vertices has minimum out-degree `s + t`
but admits no `(s, t)`-out-degree partition, establishing the lower bound
$F(s, t) \ge s + t + 1$. -/
@[category test, AMS 5]
theorem completeLoopless_not_hasOutDegreePartition (s t : ℕ) :
    (completeLoopless (Fin (s + t + 1))).HasMinOutDegree (s + t) ∧
    ¬ (completeLoopless (Fin (s + t + 1))).HasOutDegreePartition s t := by
  constructor
  · refine ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, fun v _ => ?_⟩
    rw [completeLoopless_outDegreeIn (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  · rintro ⟨A, B, hdisj, hunion, hA, hB⟩
    have hloop : ∀ v : Fin (s + t + 1), ¬ (completeLoopless (Fin (s + t + 1))).Adj v v :=
      fun _ h => h rfl
    have hAcard : s + 1 ≤ A.card := card_ge_succ_of_hasMinOutDegreeIn _ hloop hA
    have hBcard : t + 1 ≤ B.card := card_ge_succ_of_hasMinOutDegreeIn _ hloop hB
    have hsum : A.card + B.card = s + t + 1 := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h
      omega
    omega

end AlonStiebitzDigraphPartition
