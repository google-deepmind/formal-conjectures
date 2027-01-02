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
# The rainbow arborescence conjecture

Let $G$ be the union of $n-1$ color classes $A_1, \dots, A_{n-1}$, each forming a spanning
arborescence on the same $n$ vertices (parallel arcs of different colors are allowed, as in
Section 1.1 of [arXiv:2412.15457v2](https://arxiv.org/html/2412.15457v2)). The rainbow
arborescence conjecture asserts that one can choose one arc from each color class $A_i$ so that
the chosen arcs form a spanning arborescence.

The conjecture is open. It is known when the underlying undirected graph is a cycle (Theorem 4.9
of arXiv:2412.15457v2), and the fixed-root decision problem is NP-complete.

*References:*
* K. Bérczi, T. Király, Y. Yamaguchi, and Y. Yokoi, *Rainbow Arborescence Conjecture*, 2024–2025.
  [arXiv:2412.15457v2](https://arxiv.org/abs/2412.15457)
-/

@[expose] public section

open Finset Relation

namespace RainbowArborescenceConjecture

/-- The in-degree of `v` in the arc set `A`. -/
def inDegree {n : ℕ} (A : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (A.filter fun e => e.2 = v).card

/-- An out-arborescence rooted at `r` that spans every vertex of `Fin n`. -/
def IsSpanningArborescence (n : ℕ) (r : Fin n) (A : Finset (Fin n × Fin n)) : Prop :=
  A.card = n - 1 ∧ (∀ e ∈ A, e.1 ≠ e.2) ∧
    ∀ v : Fin n, ReflTransGen (fun x y => (x, y) ∈ A) r v

/-- Some root makes `A` a spanning arborescence. -/
def HasSpanningArborescence (n : ℕ) (A : Finset (Fin n × Fin n)) : Prop :=
  ∃ r : Fin n, IsSpanningArborescence n r A

/--
**The rainbow arborescence conjecture** (Conjecture 1.1 of [arXiv:2412.15457v2]).

If $A_1,\dots,A_{n-1}$ are spanning arborescences on $n$ vertices (possibly sharing oriented
endpoint pairs across different colors, representing parallel colored arcs), then one can choose
one arc from each so that the chosen arcs form a spanning arborescence.
-/
@[category research open, AMS 5]
theorem rainbow_arborescence_conjecture {n : ℕ} (hn : 1 ≤ n)
    (A : Fin (n - 1) → Finset (Fin n × Fin n))
    (hA : ∀ i, HasSpanningArborescence n (A i)) :
    ∃ f : Fin (n - 1) → Fin n × Fin n,
      (∀ i, f i ∈ A i) ∧ Function.Injective f ∧
        HasSpanningArborescence n (univ.image f) := by
  sorry

/-- The in-degrees of an arc set sum to the number of arcs. -/
@[category API, AMS 5]
lemma sum_inDegree {n : ℕ} (A : Finset (Fin n × Fin n)) :
    ∑ v, inDegree A v = A.card := by
  simpa [inDegree] using
    (card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin n => e.2) (t := univ)
      fun e _ => mem_univ _).symm

/-- In a spanning arborescence rooted at `r`, every non-root has an incoming arc. -/
@[category test, AMS 5]
theorem spanningArborescence_indeg_nonroot_pos {n : ℕ} {r v : Fin n}
    {A : Finset (Fin n × Fin n)} (hA : IsSpanningArborescence n r A) (hv : v ≠ r) :
    0 < inDegree A v := by
  have hreach := hA.2.2 v
  rcases ReflTransGen.cases_tail hreach with h | ⟨u, _, hu⟩
  · exact (hv h).elim
  · exact card_pos.mpr ⟨(u, v), by simp [hu]⟩

/-- In a spanning arborescence rooted at `r`, the root has in-degree $0$ and every other
vertex has in-degree $1$. -/
@[category test, AMS 5]
theorem spanningArborescence_indeg_root_zero {n : ℕ} {r : Fin n}
    {A : Finset (Fin n × Fin n)} (hA : IsSpanningArborescence n r A) :
    inDegree A r = 0 := by
  have hpos : ∀ v, v ≠ r → 1 ≤ inDegree A v := fun v hv =>
    spanningArborescence_indeg_nonroot_pos hA hv
  have hsum : ∑ v, inDegree A v = n - 1 := by
    rw [sum_inDegree, hA.1]
  have herase : n - 1 ≤ ∑ v ∈ univ.erase r, inDegree A v := by
    have : ∑ v ∈ univ.erase r, 1 ≤ ∑ v ∈ univ.erase r, inDegree A v :=
      sum_le_sum fun v hv => hpos v (ne_of_mem_erase hv)
    have hcard : (univ.erase r).card = n - 1 := by
      simp
    simpa [hcard] using this
  have hsplit : inDegree A r + ∑ v ∈ univ.erase r, inDegree A v = n - 1 := by
    have := sum_erase_add (s := univ) (f := inDegree A) (mem_univ r)
    omega
  omega

/-- In a spanning arborescence rooted at `r`, every non-root has in-degree $1$. -/
@[category test, AMS 5]
theorem spanningArborescence_indeg_nonroot_one {n : ℕ} {r v : Fin n}
    {A : Finset (Fin n × Fin n)} (hA : IsSpanningArborescence n r A) (hv : v ≠ r) :
    inDegree A v = 1 := by
  have hpos : ∀ w, w ≠ r → 1 ≤ inDegree A w := fun w hw =>
    spanningArborescence_indeg_nonroot_pos hA hw
  have hroot : inDegree A r = 0 := spanningArborescence_indeg_root_zero hA
  have hsum : ∑ w, inDegree A w = n - 1 := by
    rw [sum_inDegree, hA.1]
  have hsplit : ∑ w ∈ univ.erase r, inDegree A w = n - 1 := by
    have := sum_erase_add (s := univ) (f := inDegree A) (mem_univ r)
    omega
  have hrest : ∑ w ∈ (univ.erase r).erase v, 1 ≤
      ∑ w ∈ (univ.erase r).erase v, inDegree A w :=
    sum_le_sum fun w hw => hpos w (ne_of_mem_erase (mem_of_mem_erase hw))
  have hcard : ((univ.erase r).erase v).card = n - 2 := by
    have hr : (univ.erase r).card = n - 1 := by simp
    have hv' : v ∈ univ.erase r := mem_erase.mpr ⟨hv, mem_univ v⟩
    rw [card_erase_of_mem hv', hr]
    omega
  have hsplitv : inDegree A v + ∑ w ∈ (univ.erase r).erase v, inDegree A w = n - 1 := by
    have hv' : v ∈ univ.erase r := mem_erase.mpr ⟨hv, mem_univ v⟩
    have := sum_erase_add (s := univ.erase r) (f := inDegree A) hv'
    omega
  have hposv : 1 ≤ inDegree A v := hpos v hv
  simp at hrest
  omega

/-- The rainbow arborescence conjecture holds for $n = 1$. -/
@[category test, AMS 5]
theorem rainbow_arborescence_one
    (A : Fin (1 - 1) → Finset (Fin 1 × Fin 1))
    (_hA : ∀ i, HasSpanningArborescence 1 (A i)) :
    ∃ f : Fin (1 - 1) → Fin 1 × Fin 1,
      (∀ i, f i ∈ A i) ∧ Function.Injective f ∧
        HasSpanningArborescence 1 (univ.image f) := by
  let f : Fin (1 - 1) → Fin 1 × Fin 1 := fun i =>
    Fin.elim0 (i.cast (by decide))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    exact (i.cast (by decide)).elim0
  · intro i
    exact (i.cast (by decide)).elim0
  · refine ⟨0, ?_, ?_, ?_⟩
    · simp [f]
    · intro e he
      simp [f] at he
    · intro v
      fin_cases v
      exact ReflTransGen.refl

/-- The rainbow arborescence conjecture holds for $n = 2$. -/
@[category test, AMS 5]
theorem rainbow_arborescence_two
    (A : Fin (2 - 1) → Finset (Fin 2 × Fin 2))
    (hA : ∀ i, HasSpanningArborescence 2 (A i)) :
    ∃ f : Fin (2 - 1) → Fin 2 × Fin 2,
      (∀ i, f i ∈ A i) ∧ Function.Injective f ∧
        HasSpanningArborescence 2 (univ.image f) := by
  obtain ⟨r, hcard, hloop, hreach⟩ := hA 0
  have hcard1 : (A 0).card = 1 := by simpa using hcard
  obtain ⟨e, he⟩ := card_eq_one.mp hcard1
  have heA : e ∈ A 0 := by simp [he]
  have hne : e.1 ≠ e.2 := hloop e heA
  let f : Fin (2 - 1) → Fin 2 × Fin 2 := fun _ => e
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exact heA
  · intro i j _
    fin_cases i
    fin_cases j
    rfl
  · refine ⟨r, ?_, ?_, ?_⟩
    · simp [f]
    · intro e' he'
      have : e' = e := by
        have himg : (univ.image f) = {e} := by
          ext x
          simp [f]
        simpa [himg] using he'
      simpa [this] using hne
    · intro v
      have himg : (univ.image f) = {e} := by
        ext x
        simp [f]
      have hreach' : ReflTransGen (fun x y => (x, y) ∈ A 0) r v := hreach v
      refine (ReflTransGen.mono ?_ : _) r v hreach'
      intro x y hxy
      have : (x, y) = e := by
        have : (x, y) ∈ A 0 := hxy
        simpa [he] using this
      simp [f, this]

/-- Two differently colored copies of the same $3$-vertex out-star (parallel arcs of different
colors) form a valid instance with a rainbow spanning arborescence. -/
@[category test, AMS 5]
theorem rainbow_arborescence_parallel_outstars :
    let S : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2)}
    let A : Fin (3 - 1) → Finset (Fin 3 × Fin 3) := fun _ => S
    (∀ i, HasSpanningArborescence 3 (A i)) ∧
      ∃ f : Fin (3 - 1) → Fin 3 × Fin 3,
        (∀ i, f i ∈ A i) ∧ Function.Injective f ∧
          HasSpanningArborescence 3 (univ.image f) := by
  intro S A
  have hS : HasSpanningArborescence 3 S := by
    refine ⟨0, by decide, by decide, fun v => ?_⟩
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (by decide)
    · exact ReflTransGen.single (by decide)
  refine ⟨fun _ => hS, ![(0, 1), (0, 2)], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · have himg : univ.image ![((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3))] = S := by decide
    rw [himg]
    exact hS

end RainbowArborescenceConjecture
