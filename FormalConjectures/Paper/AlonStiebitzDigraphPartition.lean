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
showed that $F(s, t) = s + t + 1$ does not suffice in general for directed graphs. Recent work
reduces the existence of $F(s, t)$ for all $s, t \ge 1$ to the single open case $s = t = 2$.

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
* [OPG] [Open Problem Garden: Splitting a digraph with minimum outdegree constraints](https://www.openproblemgarden.org/op/splitting_a_digraph_with_minimum_outdegree_constraints)
-/

@[expose] public section

namespace AlonStiebitzDigraphPartition

/-- A finite simple loopless directed graph on vertex type `V`. -/
structure Digraph (V : Type*) where
  /-- Directed adjacency relation: `adj u v` means there is a directed edge from `u` to `v`. -/
  adj : V → V → Prop
  /-- The digraph has no self-loops. -/
  loopless : ∀ v, ¬ adj v v

/-- The complete loopless digraph on `V`, containing a directed edge `u → v` for all `u ≠ v`. -/
def completeDigraph (V : Type*) : Digraph V where
  adj u v := u ≠ v
  loopless _ h := h rfl

instance completeDigraph_decidableRel {V : Type*} [DecidableEq V] :
    DecidableRel (completeDigraph V).adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- The out-degree of vertex `v` inside the induced subdigraph on `S`. -/
def outDegreeIn {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (S : Finset V) (v : V) : ℕ :=
  (S.filter (D.adj v)).card

/-- The induced subdigraph `D[S]` is nonempty and has minimum out-degree at least `k`. -/
def HasMinOutDegreeIn {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (S : Finset V) (k : ℕ) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, k ≤ outDegreeIn D S v

/-- The digraph `D` is nonempty and has minimum out-degree at least `k`. -/
def HasMinOutDegree {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (k : ℕ) : Prop :=
  HasMinOutDegreeIn D Finset.univ k

/-- The vertex set of `D` can be partitioned into two disjoint nonempty parts `A` and `B`
such that `D[A]` has minimum out-degree at least `s` and `D[B]` has minimum out-degree at
least `t`. -/
def HasOutDegreePartition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.adj] (s t : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧
    HasMinOutDegreeIn D A s ∧ HasMinOutDegreeIn D B t

/-- **The Alon–Stiebitz digraph partition conjecture.**
For all integers $s, t \ge 1$, there exists $F \in \mathbb{N}$ such that every finite loopless
digraph with minimum out-degree at least $F$ can be partitioned into two nonempty induced
subdigraphs with minimum out-degrees at least $s$ and $t$, respectively. -/
@[category research open, AMS 5]
theorem alon_stiebitz_digraph_partition_conjecture (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ F : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (D : Digraph V) [DecidableRel D.adj],
      HasMinOutDegree D F → HasOutDegreePartition D s t := by
  sorry

/-- **The $s = t = 2$ case of the Alon–Stiebitz conjecture.**
There exists $F \in \mathbb{N}$ such that every finite loopless digraph with minimum out-degree
at least $F$ can be partitioned into two nonempty induced subdigraphs each having minimum
out-degree at least $2$. -/
@[category research open, AMS 5]
theorem alon_stiebitz_digraph_partition_conjecture.variants.two_two :
    ∃ F : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (D : Digraph V) [DecidableRel D.adj],
      HasMinOutDegree D F → HasOutDegreePartition D 2 2 := by
  sorry

/-- Any nonempty vertex subset inducing minimum out-degree at least `k` in a loopless digraph
must contain at least `k + 1` vertices. -/
@[category test, AMS 5]
theorem card_ge_succ_of_hasMinOutDegreeIn {V : Type*} [DecidableEq V]
    (D : Digraph V) [DecidableRel D.adj] {S : Finset V} {k : ℕ}
    (hS : HasMinOutDegreeIn D S k) : k + 1 ≤ S.card := by
  obtain ⟨⟨v, hv⟩, hdeg⟩ := hS
  have hsub : S.filter (D.adj v) ⊆ S.erase v := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_erase]
    refine ⟨?_, hw.1⟩
    rintro rfl
    exact D.loopless w hw.2
  have hcard : outDegreeIn D S v ≤ (S.erase v).card := Finset.card_le_card hsub
  have herase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hv⟩
  have hk : k ≤ outDegreeIn D S v := hdeg v hv
  omega

/-- Out-degree partitions are symmetric in `s` and `t`. -/
@[category test, AMS 5]
theorem hasOutDegreePartition_symm {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.adj] {s t : ℕ}
    (h : HasOutDegreePartition D s t) : HasOutDegreePartition D t s := by
  obtain ⟨A, B, hdisj, hunion, hA, hB⟩ := h
  exact ⟨B, A, hdisj.symm, by rw [Finset.union_comm, hunion], hB, hA⟩

/-- Out-degree partitions are downward monotone in the degree thresholds `s` and `t`. -/
@[category test, AMS 5]
theorem hasOutDegreePartition_mono {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.adj] {s t s' t' : ℕ}
    (h : HasOutDegreePartition D s t) (hs : s' ≤ s) (ht : t' ≤ t) :
    HasOutDegreePartition D s' t' := by
  obtain ⟨A, B, hdisj, hunion, ⟨hAne, hAdeg⟩, ⟨hBne, hBdeg⟩⟩ := h
  exact ⟨A, B, hdisj, hunion,
    ⟨hAne, fun v hv => le_trans hs (hAdeg v hv)⟩,
    ⟨hBne, fun v hv => le_trans ht (hBdeg v hv)⟩⟩

/-- In a complete loopless digraph, the out-degree of any vertex `v ∈ S` inside `S` is
`S.card - 1`. -/
@[category test, AMS 5]
theorem completeDigraph_outDegreeIn {V : Type*} [DecidableEq V]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    outDegreeIn (completeDigraph V) S v = S.card - 1 := by
  have heq : S.filter ((completeDigraph V).adj v) = S.erase v := by
    ext w
    rw [Finset.mem_filter, Finset.mem_erase]; simp [completeDigraph, ne_comm, and_comm]
  rw [outDegreeIn, heq, Finset.card_erase_of_mem hv]

/-- The complete loopless digraph on `s + t + 2` vertices has minimum out-degree `s + t + 1`
and admits an `(s, t)`-out-degree partition. -/
@[category test, AMS 5]
theorem completeDigraph_hasOutDegreePartition (s t : ℕ) :
    HasMinOutDegree (completeDigraph (Fin (s + t + 2))) (s + t + 1) ∧
    HasOutDegreePartition (completeDigraph (Fin (s + t + 2))) s t := by
  constructor
  · refine ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, fun v _ => ?_⟩
    rw [completeDigraph_outDegreeIn (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  · let A : Finset (Fin (s + t + 2)) := Finset.univ.filter (fun x => x.val < s + 1)
    let B : Finset (Fin (s + t + 2)) := Finset.univ.filter (fun x => s + 1 ≤ x.val)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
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
      rw [completeDigraph_outDegreeIn hv, hAcard]
      omega
    · refine ⟨Finset.card_pos.mp (by omega), fun v hv => ?_⟩
      rw [completeDigraph_outDegreeIn hv, hBcard]
      omega

/-- The complete loopless digraph on `s + t + 1` vertices has minimum out-degree `s + t`
but admits no `(s, t)`-out-degree partition, establishing the lower bound
$F(s, t) \ge s + t + 1$. -/
@[category test, AMS 5]
theorem completeDigraph_not_hasOutDegreePartition (s t : ℕ) :
    HasMinOutDegree (completeDigraph (Fin (s + t + 1))) (s + t) ∧
    ¬ HasOutDegreePartition (completeDigraph (Fin (s + t + 1))) s t := by
  constructor
  · refine ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, fun v _ => ?_⟩
    rw [completeDigraph_outDegreeIn (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  · rintro ⟨A, B, hdisj, hunion, hA, hB⟩
    have hAcard : s + 1 ≤ A.card := card_ge_succ_of_hasMinOutDegreeIn _ hA
    have hBcard : t + 1 ≤ B.card := card_ge_succ_of_hasMinOutDegreeIn _ hB
    have hsum : A.card + B.card = s + t + 1 := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h
      omega
    omega

end AlonStiebitzDigraphPartition
