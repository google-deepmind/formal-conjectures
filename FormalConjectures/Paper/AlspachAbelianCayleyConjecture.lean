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
# Alspach's conjecture on Hamiltonian decompositions of abelian Cayley graphs

Let $A$ be a finite abelian group and let $S \subseteq A$ be symmetric, with $0 \notin S$. The
Cayley graph $\mathrm{Cay}(A, S)$ has an edge between $x$ and $y$ when $y - x \in S$. If
$|S| = 2k$ and the graph is connected, then it is $2k$-regular. Alspach conjectured that every
such graph decomposes into $k$ edge-disjoint Hamiltonian cycles.

The case $k = 1$ is elementary: a connected $2$-regular graph is a single Hamiltonian cycle.
Bermond, Favaron and Mahéo proved the case $k = 2$. The conjecture remains open for $k \ge 3$,
including the $6$-regular case.

*References:*
* B. Alspach, *Research Problem 59*, Discrete Math. **50** (1984), 115.
* J.-C. Bermond, O. Favaron and M. Mahéo, *Hamiltonian decomposition of Cayley graphs of
  degree $4$*, J. Combin. Theory Ser. B **46** (1989), 142–153.
-/

@[expose] public section

open Finset SimpleGraph

namespace AlspachAbelianCayleyConjecture

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- The undirected Cayley graph of an additive group with connection set `S`.
Two distinct vertices are adjacent when their difference, in either order, lies in `S`.
If `S` is symmetric this is equivalent to `y - x ∈ S`. -/
@[category API, AMS 5]
def cayleyGraph (S : Finset A) : SimpleGraph A where
  Adj x y := x ≠ y ∧ (y - x ∈ S ∨ x - y ∈ S)
  symm.symm x y := by
    rintro ⟨hne, h | h⟩
    · exact ⟨hne.symm, Or.inr h⟩
    · exact ⟨hne.symm, Or.inl h⟩

/-- A connection set is symmetric, avoids `0`, and is closed under negation. -/
@[category API, AMS 5]
def IsSymmetricConnectionSet (S : Finset A) : Prop :=
  0 ∉ S ∧ ∀ s ∈ S, -s ∈ S

instance (S : Finset A) : DecidableRel (cayleyGraph S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

omit [Fintype A] in
omit [Fintype A] [DecidableEq A] in
/-- If `S` is symmetric, adjacency is membership of the difference in `S`. -/
@[category API, AMS 5]
lemma cayleyGraph_adj {S : Finset A} (hS : IsSymmetricConnectionSet S) {x y : A} :
    (cayleyGraph S).Adj x y ↔ y - x ∈ S := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [neg_sub] using hS.2 _ h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro hxy
    subst hxy
    exact hS.1 (by simpa using h)

/-- A symmetric loopless Cayley graph is regular of degree `|S|`. -/
@[category test, AMS 5]
theorem cayleyGraph_isRegular {S : Finset A} (hS : IsSymmetricConnectionSet S) :
    (cayleyGraph S).IsRegularOfDegree S.card := by
  intro x
  have hneigh : (cayleyGraph S).neighborFinset x = S.image fun s => x + s := by
    ext y
    simp only [mem_neighborFinset, mem_image, cayleyGraph_adj hS]
    constructor
    · intro h
      exact ⟨y - x, h, by abel⟩
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
  have hinj : Function.Injective fun s : A => x + s := fun _ _ h => add_left_cancel h
  rw [degree, hneigh, card_image_of_injective _ hinj]

omit [Fintype A] [DecidableEq A] in
/-- Translation is a graph automorphism of a Cayley graph. -/
@[category API, AMS 5]
lemma cayleyGraph_adj_add {S : Finset A} {x y z : A} :
    (cayleyGraph S).Adj (x + z) (y + z) ↔ (cayleyGraph S).Adj x y := by
  simp [cayleyGraph, add_sub_add_right_eq_sub]

omit [Fintype A] [DecidableEq A] in
/-- Reachability is invariant under translation. -/
@[category API, AMS 5]
lemma reachable_add {S : Finset A} {x y : A}
    (h : (cayleyGraph S).Reachable x y) (z : A) :
    (cayleyGraph S).Reachable (x + z) (y + z) := by
  obtain ⟨p⟩ := h
  refine ⟨p.map ⟨fun w => w + z, ?_⟩⟩
  intro a b hab
  exact (cayleyGraph_adj_add (z := z)).2 hab

omit [Fintype A] [DecidableEq A] in
/-- If `S` generates `A`, then the Cayley graph is connected. -/
@[category test, AMS 5]
theorem cayleyGraph_connected_of_closure_eq_top {S : Finset A}
    (hS : IsSymmetricConnectionSet S) (hgen : AddSubgroup.closure (S : Set A) = ⊤) :
    (cayleyGraph S).Connected := by
  have hreach0 : ∀ x : A, (cayleyGraph S).Reachable 0 x := by
    intro x
    have hx : x ∈ AddSubgroup.closure (S : Set A) := by
      simp [hgen]
    refine AddSubgroup.closure_induction (p := fun g _ => (cayleyGraph S).Reachable 0 g)
      ?_ ?_ ?_ ?_ hx
    · intro s hs
      exact Adj.reachable ((cayleyGraph_adj hS).2 (by simpa using hs))
    · exact Reachable.refl _
    · intro x y _ _ hx hy
      have hy' : (cayleyGraph S).Reachable x (x + y) := by
        simpa [add_comm] using reachable_add hy x
      exact hx.trans hy'
    · intro x _ hx
      simpa using reachable_add hx.symm (-x)
  exact (@connected_iff_exists_forall_reachable A (cayleyGraph S)).2 ⟨0, hreach0⟩

omit [Fintype A] [DecidableEq A] in
/-- The Cayley graph of a symmetric connection set is connected if and only if the connection
set generates the group. -/
@[category test, AMS 5]
theorem cayleyGraph_connected_iff_closure_eq_top {S : Finset A}
    (hS : IsSymmetricConnectionSet S) :
    (cayleyGraph S).Connected ↔ AddSubgroup.closure (S : Set A) = ⊤ := by
  constructor
  · intro hconn
    refine eq_top_iff.2 ?_
    intro x _
    have hwalk : (cayleyGraph S).Reachable 0 x := hconn.preconnected 0 x
    obtain ⟨p⟩ := hwalk
    -- Every step of a walk adds an element of `S`, so the endpoint lies in the closure.
    have hstep : ∀ {u v : A}, (cayleyGraph S).Walk u v →
        u ∈ AddSubgroup.closure (S : Set A) → v ∈ AddSubgroup.closure (S : Set A) := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u w v hadj q ih =>
        intro hu
        have hs : w - u ∈ S := (cayleyGraph_adj hS).1 hadj
        have hw : w ∈ AddSubgroup.closure (S : Set A) := by
          have : w = u + (w - u) := by abel
          rw [this]
          exact AddSubgroup.add_mem _ hu (AddSubgroup.subset_closure hs)
        exact ih hw
    exact hstep p (AddSubgroup.zero_mem _)
  · exact cayleyGraph_connected_of_closure_eq_top hS

/-- A Hamiltonian cycle, given by an ordering of the vertices in which consecutive vertices,
including the last and the first, are adjacent. -/
@[category API, AMS 5]
def IsHamiltonianCycleOrder {W : Type*} (H : SimpleGraph W) {n : ℕ} [NeZero n]
    (σ : Fin n ≃ W) : Prop :=
  3 ≤ n ∧ ∀ i, H.Adj (σ i) (σ (i + 1))

/-- The edges of the cycle determined by a Hamiltonian ordering. -/
@[category API, AMS 5]
def cycleEdgeFinset {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ} [NeZero n]
    (σ : Fin n ≃ W) : Finset (Sym2 W) :=
  univ.image fun i => s(σ i, σ (i + 1))

/-- A graph has a Hamiltonian decomposition into `k` cycles if its edges split into `k`
Hamiltonian cycles. -/
@[category API, AMS 5]
def HasHamiltonianDecomposition (G : SimpleGraph A) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  let n := Fintype.card A
  ∃ (_ : NeZero n) (σ : Fin k → Fin n ≃ A),
    (∀ i, IsHamiltonianCycleOrder G (σ i)) ∧
      (∀ i j, i ≠ j → Disjoint (cycleEdgeFinset (σ i)) (cycleEdgeFinset (σ j))) ∧
        univ.biUnion (fun i => cycleEdgeFinset (σ i)) = G.edgeFinset

/--
**Alspach's conjecture on abelian Cayley graphs (1984).**

Every connected Cayley graph of a finite abelian group with a symmetric connection set of size
`2k` decomposes into `k` edge-disjoint Hamiltonian cycles.
-/
@[category research open, AMS 5]
theorem alspach_abelian_cayley_conjecture :
    ∀ {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
      (S : Finset A) (k : ℕ),
      3 ≤ Fintype.card A → 1 ≤ k → IsSymmetricConnectionSet S → S.card = 2 * k →
        (cayleyGraph S).Connected →
          HasHamiltonianDecomposition (cayleyGraph S) k := by
  sorry

/-- The connection set `{1, -1}` of the `5`-cycle. -/
@[category API, AMS 5]
def cycle5Connection : Finset (ZMod 5) := {1, -1}

/-- `{1, -1}` is a symmetric connection set in `ℤ/5ℤ`. -/
@[category API, AMS 5]
lemma cycle5Connection_symmetric : IsSymmetricConnectionSet cycle5Connection := by
  constructor
  · decide
  · decide

/-- The Cayley graph of `ℤ/5ℤ` with connection set `{1, -1}` is `2`-regular. -/
@[category test, AMS 5]
theorem cycle5_isRegularOfDegree_two :
    (cayleyGraph cycle5Connection).IsRegularOfDegree 2 := by
  have hcard : cycle5Connection.card = 2 := by decide
  simpa [hcard] using cayleyGraph_isRegular cycle5Connection_symmetric

/-- The standard ordering of `ℤ/5ℤ`. -/
@[category API, AMS 5]
def zmod5Order : Fin 5 ≃ ZMod 5 :=
  (ZMod.finEquiv 5).toEquiv

/-- The standard ordering of `ℤ/5ℤ` is a Hamiltonian cycle of `Cay(ℤ/5ℤ, {1, -1})`. -/
@[category API, AMS 5]
lemma zmod5Order_cycle :
    IsHamiltonianCycleOrder (cayleyGraph cycle5Connection) zmod5Order := by
  refine ⟨by decide, ?_⟩
  intro i
  fin_cases i <;> decide

/-- `Cay(ℤ/5ℤ, {1, -1})` is connected. -/
@[category test, AMS 5]
theorem cycle5_connected : (cayleyGraph cycle5Connection).Connected := by
  refine (@connected_iff_exists_forall_reachable (ZMod 5) (cayleyGraph cycle5Connection)).2 ⟨0, ?_⟩
  intro x
  have hadj {a b : ZMod 5} (h : b - a ∈ cycle5Connection) :
      (cayleyGraph cycle5Connection).Adj a b :=
    (cayleyGraph_adj cycle5Connection_symmetric).2 h
  fin_cases x
  · exact Reachable.refl _
  · exact Adj.reachable (hadj (by decide))
  · exact (Adj.reachable (hadj (a := 0) (b := 1) (by decide))).trans
      (Adj.reachable (hadj (by decide)))
  · exact (Adj.reachable (hadj (a := 0) (b := 4) (by decide))).trans
      (Adj.reachable (hadj (by decide)))
  · exact Adj.reachable (hadj (by decide))

/-- `Cay(ℤ/5ℤ, {1, -1})` decomposes into one Hamiltonian cycle. -/
@[category test, AMS 5]
theorem cycle5_hasHamiltonianDecomposition :
    HasHamiltonianDecomposition (cayleyGraph cycle5Connection) 1 := by
  refine ⟨⟨by decide⟩, fun _ => zmod5Order, fun _ => zmod5Order_cycle, ?_, ?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · decide

/-- The complete connection set of `ℤ/5ℤ`. -/
@[category API, AMS 5]
def complete5Connection : Finset (ZMod 5) := {1, 2, 3, 4}

/-- `{1, 2, 3, 4}` is a symmetric connection set in `ℤ/5ℤ`. -/
@[category API, AMS 5]
lemma complete5Connection_symmetric : IsSymmetricConnectionSet complete5Connection := by
  constructor
  · decide
  · decide

/-- The first Hamiltonian ordering of `K₅ = Cay(ℤ/5ℤ, {1, 2, 3, 4})`. -/
@[category API, AMS 5]
def complete5Order₁ : Fin 5 ≃ ZMod 5 :=
  zmod5Order

/-- The second Hamiltonian ordering of `K₅`, stepping by `2`. -/
@[category API, AMS 5]
def complete5Fun₂ : Fin 5 → ZMod 5 :=
  ![0, 2, 4, 1, 3]

@[category API, AMS 5]
lemma complete5Fun₂_bijective : Function.Bijective complete5Fun₂ := by
  decide

/-- The second ordering of `K₅`. -/
@[category API, AMS 5]
noncomputable def complete5Order₂ : Fin 5 ≃ ZMod 5 :=
  Equiv.ofBijective complete5Fun₂ complete5Fun₂_bijective

/-- The first ordering is a Hamiltonian cycle of `K₅`. -/
@[category API, AMS 5]
lemma complete5Order₁_cycle :
    IsHamiltonianCycleOrder (cayleyGraph complete5Connection) complete5Order₁ := by
  refine ⟨by decide, ?_⟩
  intro i
  fin_cases i <;> decide

/-- The second ordering is a Hamiltonian cycle of `K₅`. -/
@[category API, AMS 5]
lemma complete5Order₂_cycle :
    IsHamiltonianCycleOrder (cayleyGraph complete5Connection) complete5Order₂ := by
  refine ⟨by decide, ?_⟩
  intro i
  fin_cases i <;> decide

/-- `K₅ = Cay(ℤ/5ℤ, {1, 2, 3, 4})` decomposes into two Hamiltonian cycles. -/
@[category test, AMS 5]
theorem complete5_hasHamiltonianDecomposition :
    HasHamiltonianDecomposition (cayleyGraph complete5Connection) 2 := by
  refine ⟨⟨by decide⟩, ![complete5Order₁, complete5Order₂], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact complete5Order₁_cycle
    · exact complete5Order₂_cycle
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · decide
    · decide
    · exact (hij rfl).elim
  · decide

end AlspachAbelianCayleyConjecture
