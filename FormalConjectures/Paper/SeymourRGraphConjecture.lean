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
# Seymour's generalized Berge–Fulkerson conjecture for $r$-graphs (1979)

An $r$-graph is an $r$-regular loopless multigraph in which every odd set of vertices is joined
to its complement by at least $r$ edges. Seymour conjectured that every $r$-graph has $2r$
perfect matchings such that every edge lies in exactly two of them.

For $r = 3$, every bridgeless cubic graph is a $3$-graph, and the statement is the
Berge–Fulkerson conjecture. The general conjecture remains open.

*References:*
* P. D. Seymour, *On multi-colourings of cubic graphs, and conjectures of Fulkerson and
  Tutte*, Proc. London Math. Soc. (3) **38** (1979), 423–460.
* [Berge–Fulkerson conjecture](https://en.wikipedia.org/wiki/Fulkerson_conjecture)
-/

@[expose] public section

open Finset

namespace SeymourRGraphConjecture

/-- A finite loopless multigraph, given by the two endpoints of each edge. -/
structure Multigraph (V E : Type*) where
  /-- The two endpoints of an edge. -/
  endpoints : E → Sym2 V
  /-- No edge is a loop. -/
  loopless : ∀ e, ¬ (endpoints e).IsDiag

namespace Multigraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- `e` is incident with `v`. -/
def incident (G : Multigraph V E) (v : V) (e : E) : Prop :=
  v ∈ G.endpoints e

instance (G : Multigraph V E) (v : V) (e : E) : Decidable (G.incident v e) :=
  inferInstanceAs (Decidable (v ∈ G.endpoints e))

/-- The number of edges incident with `v`. -/
def degree (G : Multigraph V E) (v : V) : ℕ :=
  (univ.filter fun e => G.incident v e).card

/-- `e` has one end in `X` and the other end outside `X`. -/
def IsCutEdge (G : Multigraph V E) (X : Finset V) (e : E) : Prop :=
  (∃ u ∈ X, G.incident u e) ∧ ∃ v ∉ X, G.incident v e

instance (G : Multigraph V E) (X : Finset V) (e : E) : Decidable (G.IsCutEdge X e) :=
  inferInstanceAs (Decidable ((∃ u ∈ X, G.incident u e) ∧ ∃ v ∉ X, G.incident v e))

/-- The edges with one end in `X` and the other end outside `X`. -/
def cutEdges (G : Multigraph V E) (X : Finset V) : Finset E :=
  univ.filter (G.IsCutEdge X)

/-- `G` is an `r`-graph if it is `r`-regular and every odd vertex set has cut size at least `r`. -/
def IsRGraph (G : Multigraph V E) (r : ℕ) : Prop :=
  (∀ v, G.degree v = r) ∧ ∀ X : Finset V, Odd X.card → r ≤ (G.cutEdges X).card

/-- `M` is a perfect matching: every vertex is incident with exactly one edge of `M`. -/
def IsPerfectMatching (G : Multigraph V E) (M : Finset E) : Prop :=
  ∀ v, (M.filter fun e => G.incident v e).card = 1

/-- `G` has `k` perfect matchings covering every edge exactly twice. -/
def HasDoubleMatchingCover (G : Multigraph V E) (k : ℕ) : Prop :=
  ∃ M : Fin k → Finset E,
    (∀ i, G.IsPerfectMatching (M i)) ∧
      ∀ e, (univ.filter fun i => e ∈ M i).card = 2

end Multigraph

open Multigraph

/--
**Seymour's generalized Berge–Fulkerson conjecture (1979).**

Every $r$-graph has $2r$ perfect matchings such that every edge lies in exactly two of them.
-/
@[category research open, AMS 5]
theorem seymour_generalized_berge_fulkerson_conjecture :
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Multigraph V E) (r : ℕ), G.IsRGraph r → G.HasDoubleMatchingCover (2 * r) := by
  sorry

/-- For $r \ge 1$, every $r$-graph has an even number of vertices. -/
@[category test, AMS 5]
theorem isRGraph_even_card {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Multigraph V E} {r : ℕ} (hr : 1 ≤ r) (hG : G.IsRGraph r) :
    Even (Fintype.card V) := by
  rw [← Nat.not_odd_iff_even]
  intro hodd
  have hcut : r ≤ (G.cutEdges univ).card := hG.2 univ (by simpa using hodd)
  have hempty : G.cutEdges univ = ∅ := by
    ext e
    simp only [cutEdges, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro hcut
    obtain ⟨_, v, hv, _⟩ := hcut
    exact hv (mem_univ v)
  simp [hempty] at hcut
  omega

/-- A $0$-graph has no edges. -/
@[category API, AMS 5]
lemma edge_isEmpty_of_isRGraph_zero {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Multigraph V E} (hG : G.IsRGraph 0) :
    IsEmpty E := by
  refine ⟨fun e => ?_⟩
  let p := Quot.out (G.endpoints e)
  have hab : G.endpoints e = s(p.1, p.2) := (Quot.out_eq _).symm
  have hmem : p.1 ∈ G.endpoints e := by
    rw [hab]
    exact Sym2.mem_mk_left _ _
  have : e ∈ univ.filter fun e' => G.incident p.1 e' :=
    mem_filter.mpr ⟨mem_univ e, hmem⟩
  have hpos : 0 < G.degree p.1 := card_pos.mpr ⟨e, this⟩
  have hdeg : G.degree p.1 = 0 := hG.1 p.1
  omega

/-- Every $0$-graph has a double cover by zero perfect matchings. -/
@[category test, AMS 5]
theorem hasDoubleMatchingCover_zero {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) (hG : G.IsRGraph 0) :
    G.HasDoubleMatchingCover 0 := by
  have := edge_isEmpty_of_isRGraph_zero hG
  refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro e
    exact (IsEmpty.false e).elim

/-- In a $1$-graph, the set of all edges is a perfect matching. -/
@[category API, AMS 5]
lemma univ_isPerfectMatching_of_isRGraph_one {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Multigraph V E} (hG : G.IsRGraph 1) :
    G.IsPerfectMatching univ := by
  intro v
  simpa [degree] using hG.1 v

/-- Every $1$-graph has a double cover by two copies of its unique perfect matching. -/
@[category test, AMS 5]
theorem hasDoubleMatchingCover_one {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) (hG : G.IsRGraph 1) :
    G.HasDoubleMatchingCover 2 := by
  refine ⟨fun _ => univ, fun _ => univ_isPerfectMatching_of_isRGraph_one hG, ?_⟩
  intro e
  simp

/-- If `r` perfect matchings partition the edges, duplicating each matching gives a double cover. -/
@[category test, AMS 5]
theorem hasDoubleMatchingCover_of_r_matchings {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Multigraph V E} {r : ℕ}
    (M : Fin r → Finset E) (hM : ∀ i, G.IsPerfectMatching (M i))
    (hpart : ∀ e, (univ.filter fun i => e ∈ M i).card = 1) :
    G.HasDoubleMatchingCover (2 * r) := by
  by_cases hr : r = 0
  · subst hr
    have hempty : IsEmpty E := ⟨fun e => by
      have := hpart e
      simp at this⟩
    refine ⟨fun i => Fin.elim0 (i.cast (by simp)), ?_, ?_⟩
    · intro i
      exact (i.cast (by simp)).elim0
    · intro e
      exact (hempty.false e).elim
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let idx : Fin (2 * r) → Fin r := fun i => ⟨i.1 % r, Nat.mod_lt _ hrpos⟩
    refine ⟨fun i => M (idx i), fun i => hM (idx i), ?_⟩
    intro e
    obtain ⟨i0, hi0⟩ := card_eq_one.mp (hpart e)
    have hfilter : (univ.filter fun i : Fin (2 * r) => e ∈ M (idx i)) =
        univ.filter fun i : Fin (2 * r) => idx i = i0 := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hi
        have : i0 ∈ univ.filter fun j : Fin r => e ∈ M j := by
          simp [hi0]
        have hi0mem : e ∈ M i0 := by
          have := hi0
          -- `hi0` says the filter is `{i0}`, so `i0` is the unique index containing `e`.
          have hmem : i0 ∈ univ.filter fun j : Fin r => e ∈ M j := by
            rw [this]
            simp
          simpa using hmem
        have huniq : ∀ j, e ∈ M j → j = i0 := by
          intro j hj
          have : j ∈ ({i0} : Finset (Fin r)) := by
            rw [← hi0]
            simp [hj]
          simpa using this
        exact huniq _ hi
      · intro hidx
        have hi0mem : e ∈ M i0 := by
          have hmem : i0 ∈ univ.filter fun j : Fin r => e ∈ M j := by
            rw [hi0]
            simp
          simpa using hmem
        simpa [hidx] using hi0mem
    have hcard : (univ.filter fun i : Fin (2 * r) => idx i = i0).card = 2 := by
      -- Exactly two residues in `0, …, 2r-1` equal `i0`.
      let a : Fin (2 * r) := ⟨i0.1, by omega⟩
      let b : Fin (2 * r) := ⟨i0.1 + r, by omega⟩
      have hab : a ≠ b := by
        intro h
        have : i0.1 = i0.1 + r := congrArg Fin.val h
        omega
      have hset : (univ.filter fun i : Fin (2 * r) => idx i = i0) = {a, b} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hi
          have hmod : i.1 % r = i0.1 := congrArg Fin.val hi
          have hi_lt : i.1 < 2 * r := i.2
          have : i.1 = i0.1 ∨ i.1 = i0.1 + r := by
            have hdiv := Nat.div_add_mod i.1 r
            have hlt : i.1 / r < 2 := by
              have : i.1 / r * r ≤ i.1 := Nat.div_mul_le_self _ _
              nlinarith
            interval_cases i.1 / r
            · left
              omega
            · right
              omega
          rcases this with h | h
          · left
            exact Fin.ext h
          · right
            exact Fin.ext h
        · rintro (rfl | rfl)
          · apply Fin.ext
            simp [idx, a, Nat.mod_eq_of_lt i0.2]
          · apply Fin.ext
            simp [idx, b, Nat.mod_eq_of_lt i0.2]
      rw [hset]
      simp [hab]
    rw [hfilter]
    exact hcard

/-- The multigraph with two vertices and `r` parallel edges. -/
def twoVertex (r : ℕ) : Multigraph (Fin 2) (Fin r) where
  endpoints := fun _ => s(0, 1)
  loopless := by
    intro e
    simp [Sym2.mk_isDiag_iff]

@[category API, AMS 5]
lemma twoVertex_degree (r : ℕ) (v : Fin 2) : (twoVertex r).degree v = r := by
  have hinc : ∀ e, (twoVertex r).incident v e := by
    intro e
    fin_cases v <;> simp [incident, twoVertex]
  simp [degree, hinc]

@[category API, AMS 5]
lemma twoVertex_cut_singleton (r : ℕ) (v : Fin 2) :
    (twoVertex r).cutEdges {v} = univ := by
  apply eq_univ_of_forall
  intro e
  refine mem_filter.mpr ⟨mem_univ e, ?_⟩
  fin_cases v
  · refine ⟨⟨0, mem_singleton_self _, ?_⟩, ⟨1, ?_, ?_⟩⟩
    · simp [incident, twoVertex]
    · simp
    · simp [incident, twoVertex]
  · refine ⟨⟨1, mem_singleton_self _, ?_⟩, ⟨0, ?_, ?_⟩⟩
    · simp [incident, twoVertex]
    · simp
    · simp [incident, twoVertex]

/-- The two-vertex multigraph with `r` parallel edges is an `r`-graph. -/
@[category test, AMS 5]
theorem twoVertex_isRGraph (r : ℕ) : (twoVertex r).IsRGraph r := by
  refine ⟨twoVertex_degree r, ?_⟩
  intro X hodd
  have hX : X = {0} ∨ X = {1} := by
    have hcard : X.card = 1 := by
      have hle : X.card ≤ 2 := by
        simpa using card_le_univ X
      have hpos : 0 < X.card := Odd.pos hodd
      have : X.card ≠ 2 := by
        intro h
        have : Even X.card := by simp [h]
        exact (Nat.not_even_iff_odd.mpr hodd) this
      omega
    obtain ⟨v, hv⟩ := card_eq_one.mp hcard
    fin_cases v
    · exact Or.inl hv
    · exact Or.inr hv
  rcases hX with rfl | rfl
  · simp [twoVertex_cut_singleton]
  · simp [twoVertex_cut_singleton]

/-- Any nonempty set consisting of a single edge of the two-vertex multigraph is a perfect matching. -/
@[category API, AMS 5]
lemma twoVertex_singleton_isPerfectMatching {r : ℕ} (e : Fin r) :
    (twoVertex r).IsPerfectMatching {e} := by
  intro v
  have : (({e} : Finset (Fin r)).filter fun e' => (twoVertex r).incident v e') = {e} := by
    ext e'
    fin_cases v <;> simp [incident, twoVertex]
  simp [this]

/-- The two-vertex `r`-graph has a double cover by `2r` perfect matchings. -/
@[category test, AMS 5]
theorem two_vertex_rGraph_double_cover (r : ℕ) :
    (twoVertex r).IsRGraph r ∧ (twoVertex r).HasDoubleMatchingCover (2 * r) := by
  refine ⟨twoVertex_isRGraph r, ?_⟩
  by_cases hr : r = 0
  · subst hr
    refine ⟨fun i => Fin.elim0 (i.cast (by simp)), ?_, ?_⟩
    · intro i
      exact (i.cast (by simp)).elim0
    · intro e
      exact e.elim0
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let edge : Fin (2 * r) → Fin r := fun i => ⟨i.1 % r, Nat.mod_lt _ hrpos⟩
    refine ⟨fun i => {edge i}, fun i => twoVertex_singleton_isPerfectMatching (edge i), ?_⟩
    intro e
    let a : Fin (2 * r) := ⟨e.1, by omega⟩
    let b : Fin (2 * r) := ⟨e.1 + r, by omega⟩
    have hab : a ≠ b := by
      intro h
      have : e.1 = e.1 + r := congrArg Fin.val h
      omega
    have hset : (univ.filter fun i : Fin (2 * r) => e ∈ ({edge i} : Finset (Fin r))) = {a, b} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, mem_insert]
      constructor
      · intro hi
        have hmod : i.1 % r = e.1 := (congrArg Fin.val hi).symm
        have : i.1 = e.1 ∨ i.1 = e.1 + r := by
          have hdiv := Nat.div_add_mod i.1 r
          have hlt : i.1 / r < 2 := by
            have hmul : i.1 / r * r ≤ i.1 := Nat.div_mul_le_self _ _
            have : i.1 < 2 * r := i.2
            nlinarith
          interval_cases hdivr : i.1 / r
          · left
            omega
          · right
            omega
        rcases this with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      · rintro (rfl | rfl)
        · apply Fin.ext
          simp [edge, a, Nat.mod_eq_of_lt e.2]
        · apply Fin.ext
          simp [edge, b, Nat.mod_eq_of_lt e.2]
    rw [hset]
    simp [hab]

end SeymourRGraphConjecture
