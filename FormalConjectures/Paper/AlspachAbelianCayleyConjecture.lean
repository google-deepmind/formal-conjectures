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
* J. Liu, *Hamiltonian decompositions of Cayley graphs on abelian groups of odd order*,
  J. Combin. Theory Ser. B **66** (1996), 75–86; see also
  [doi:10.1002/jgt.22223](https://doi.org/10.1002/jgt.22223).
-/

@[expose] public section

open Finset SimpleGraph

namespace AlspachAbelianCayleyConjecture

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- A connection set is symmetric, avoids `0`, and is closed under negation. -/
def IsSymmetricConnectionSet (S : Finset A) : Prop :=
  0 ∉ S ∧ ∀ s ∈ S, -s ∈ S

omit [Fintype A] [DecidableEq A] in
/-- If `S` is symmetric, adjacency in `addCayley (S : Set A)` is `y - x ∈ S`. -/
@[category test, AMS 5]
lemma addCayley_adj_iff {S : Finset A} (hS : IsSymmetricConnectionSet S) {x y : A} :
    (addCayley (S : Set A)).Adj x y ↔ y - x ∈ S := by
  rw [addCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · simpa [sub_eq_neg_add, add_comm] using h
    · have : -(y - x) ∈ S := by simpa [sub_eq_neg_add, add_comm] using h
      simpa using hS.2 _ this
  · intro h
    refine ⟨?_, Or.inl (by simpa [sub_eq_neg_add, add_comm] using h)⟩
    rintro rfl
    exact hS.1 (by simpa using h)

/-- A symmetric loopless Cayley graph is regular of degree `|S|`. -/
@[category test, AMS 5]
theorem addCayley_isRegular {S : Finset A} (hS : IsSymmetricConnectionSet S) :
    (addCayley (S : Set A)).IsRegularOfDegree S.card := by
  intro x
  have hneigh : (addCayley (S : Set A)).neighborFinset x = S.image fun s => x + s := by
    ext y
    simp only [mem_neighborFinset, mem_image, addCayley_adj_iff hS]
    constructor
    · intro h
      exact ⟨y - x, h, by abel⟩
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
  have hinj : Function.Injective fun s : A => x + s := fun _ _ h => add_left_cancel h
  rw [degree, hneigh, card_image_of_injective _ hinj]

omit [Fintype A] [DecidableEq A] in
/-- The Cayley graph of a symmetric connection set is connected if and only if the connection
set generates the group. -/
@[category test, AMS 5]
theorem addCayley_connected_iff_closure_eq_top {S : Finset A}
    (hS : IsSymmetricConnectionSet S) :
    (addCayley (S : Set A)).Connected ↔ AddSubgroup.closure (S : Set A) = ⊤ := by
  have hadj_add : ∀ {x y z : A},
      (addCayley (S : Set A)).Adj (x + z) (y + z) ↔ (addCayley (S : Set A)).Adj x y := by
    intro x y z
    simp [addCayley_adj_iff hS, add_sub_add_right_eq_sub]
  have hreach_add : ∀ {x y : A}, (addCayley (S : Set A)).Reachable x y →
      ∀ z : A, (addCayley (S : Set A)).Reachable (x + z) (y + z) := by
    intro x y ⟨p⟩ z
    exact ⟨p.map ⟨fun w => w + z, fun hab => hadj_add.2 hab⟩⟩
  constructor
  · intro hconn
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨p⟩ := hconn.preconnected 0 x
    have hstep : ∀ {u v : A}, (addCayley (S : Set A)).Walk u v →
        u ∈ AddSubgroup.closure (S : Set A) → v ∈ AddSubgroup.closure (S : Set A) := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u w v hadj q ih =>
        intro hu
        have hs : w - u ∈ S := (addCayley_adj_iff hS).1 hadj
        have hw : w ∈ AddSubgroup.closure (S : Set A) := by
          rw [show w = u + (w - u) by abel]
          exact AddSubgroup.add_mem _ hu (AddSubgroup.subset_closure hs)
        exact ih hw
    exact hstep p (AddSubgroup.zero_mem _)
  · intro hgen
    have hreach0 : ∀ x : A, (addCayley (S : Set A)).Reachable 0 x := by
      intro x
      have hx : x ∈ AddSubgroup.closure (S : Set A) := by simp [hgen]
      refine AddSubgroup.closure_induction (p := fun g _ => (addCayley (S : Set A)).Reachable 0 g)
        ?_ ?_ ?_ ?_ hx
      · intro s hs
        exact Adj.reachable ((addCayley_adj_iff hS).2 (by simpa using hs))
      · exact Reachable.refl _
      · intro x y _ _ hx hy
        exact hx.trans (by simpa [add_comm] using hreach_add hy x)
      · intro x _ hx
        simpa using hreach_add hx.symm (-x)
    exact (@connected_iff_exists_forall_reachable A (addCayley (S : Set A))).2 ⟨0, hreach0⟩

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
        (addCayley (S : Set A)).Connected →
          ∃ (v : Fin k → A) (c : ∀ i : Fin k, (addCayley (S : Set A)).Walk (v i) (v i)),
            (∀ i, (c i).IsHamiltonianCycle) ∧
              (∀ i j, i ≠ j → Disjoint (c i).edgeSet (c j).edgeSet) ∧
                (⋃ i, (c i).edgeSet) = (addCayley (S : Set A)).edgeSet := by
  sorry

end AlspachAbelianCayleyConjecture
