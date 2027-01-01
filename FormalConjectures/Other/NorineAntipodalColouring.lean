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
# Norine's antipodal colouring conjecture

Two vertices of the hypercube $Q_n$ are antipodal if they differ in every coordinate. Norine
conjectured that if the edges of $Q_n$, $n \ge 2$, are coloured red and blue so that antipodal edges
get different colours, then some two antipodal vertices are joined by a monochromatic path.

*References:*
- [Open Problem Garden](http://www.openproblemgarden.org/op/edge_antipodal_colorings_of_cubes)
- [Wolfram MathWorld](https://mathworld.wolfram.com/NorinesAntipodal-ColoringConjecture.html)
- [FeSu13] Feder, T. and Subi, C., *On hypercube labellings and antipodal monochromatic paths*.
  Discrete Appl. Math. 161 (2013), 1421--1426.
- [LeLo14] Leader, I. and Long, E., *Long geodesics in subgraphs of the cube*. Discrete Math. 326
  (2014), 29--33.
- [FrSc24] Frankston, P. and Scheinerman, D., *Proving Norine's Conjecture holds for $n=7$ via SAT
  solvers*. [arXiv:2408.02474](https://arxiv.org/abs/2408.02474)
- [KPSS25] Kirchweger, M., Peitl, T., Subercaseaux, B. and Szeider, S., *From the Finite to the
  Infinite: Sharper Asymptotic Bounds on Norin's Conjecture via SAT*.
  [arXiv:2511.08386](https://arxiv.org/abs/2511.08386)
- [WuYa26] Wu, H. and Yang, N., *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*. [arXiv:2607.19276](https://arxiv.org/abs/2607.19276)
-/

@[expose] public section

open SimpleGraph

namespace NorineAntipodalColouring

variable {n : ℕ}

/-- The antipode of a vertex of the hypercube: every coordinate is flipped. -/
def antipode (x : Fin n → Bool) : Fin n → Bool := fun i ↦ !x i

/-- The number of colour changes along a walk: the number of pairs of consecutive edges with
different colours. -/
def colourChanges {V : Type*} {G : SimpleGraph V} (c : Sym2 V → Bool) {u v : V} (p : G.Walk u v) :
    ℕ :=
  ((p.edges.map c).zip (p.edges.map c).tail).countP fun e ↦ e.1 != e.2

/-- An edge colouring of the hypercube is *antipodal* if any two antipodal edges have different
colours. -/
def IsAntipodalColouring (c : Sym2 (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, (hypercube n).Adj x y → c s(antipode x, antipode y) ≠ c s(x, y)

/--
**Norine's conjecture.** Let $n \ge 2$. If the edges of the hypercube $Q_n$ are coloured with two
colours so that antipodal edges have different colours, then some two antipodal vertices are joined
by a monochromatic path.

It was verified for $n \le 7$ [FrSc24] and for $n = 8$ [KPSS25]. Wu and Yang [WuYa26] claim a proof
for all $n$ in a preprint that is not yet refereed.
-/
-- Formalisation note: `c` is defined on all unordered pairs, but only its values on edges matter.
@[category research open, AMS 5]
theorem norine_conjecture :
    ∀ n : ℕ, 2 ≤ n → ∀ c : Sym2 (Fin n → Bool) → Bool, IsAntipodalColouring c →
      ∃ (x : Fin n → Bool) (p : (hypercube n).Walk x (antipode x)),
        p.IsPath ∧ ∃ a, ∀ e ∈ p.edges, c e = a := by
  sorry

/--
The geodesic form of Norine's conjecture: the monochromatic path can be chosen to be a geodesic,
that is, a path of length $n$. It is equivalent to a conjecture of Leader and Long
[LeLo14] on arbitrary colourings, see [KPSS25, Section 1.1], and was verified for $n = 8$ [KPSS25].
-/
@[category research open, AMS 5]
theorem norine_conjecture.variants.geodesic :
    ∀ n : ℕ, 2 ≤ n → ∀ c : Sym2 (Fin n → Bool) → Bool, IsAntipodalColouring c →
      ∃ (x : Fin n → Bool) (p : (hypercube n).Walk x (antipode x)),
        p.length = n ∧ ∃ a, ∀ e ∈ p.edges, c e = a := by
  sorry

/-- Taking antipodes twice gives the vertex back. -/
@[category test, AMS 5]
theorem antipode_antipode (x : Fin n → Bool) : antipode (antipode x) = x := by
  funext i
  simp [antipode]

/-- Taking antipodes is a graph homomorphism. -/
def antipodeHom (n : ℕ) : hypercube n →g hypercube n where
  toFun := antipode
  map_rel' := by
    intro x y h
    simpa [antipode] using h

/-- A walk without colour changes is monochromatic. -/
@[category API, AMS 5]
theorem exists_colour_of_colourChanges_eq_zero {V : Type*} {G : SimpleGraph V} (c : Sym2 V → Bool)
    {u v : V} (p : G.Walk u v) (h : colourChanges c p = 0) : ∃ a, ∀ e ∈ p.edges, c e = a := by
  induction p with
  | nil => exact ⟨true, by simp⟩
  | @cons u w _ hadj q ih =>
    cases q with
    | nil => exact ⟨c s(u, w), by simp⟩
    | cons hadj' q' =>
      simp only [colourChanges, Walk.edges_cons, List.map_cons, List.tail_cons, List.zip_cons_cons,
        List.countP_cons, Nat.add_eq_zero_iff] at h ih
      obtain ⟨a, ha⟩ := ih h.1
      have h2 := h.2
      simp only [bne_iff_ne, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h2
      refine ⟨a, fun e he ↦ ?_⟩
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · rw [h2]
        exact ha _ (by simp)
      · exact ha e (by simpa using he)

/-- A walk with at most one colour change consists of two monochromatic walks. -/
@[category API, AMS 5]
theorem exists_split_of_colourChanges_le_one {V : Type*} {G : SimpleGraph V} (c : Sym2 V → Bool)
    {u v : V} (p : G.Walk u v) (h : colourChanges c p ≤ 1) :
    ∃ (m : V) (q : G.Walk u m) (r : G.Walk m v) (a b : Bool), q.append r = p ∧
      (∀ e ∈ q.edges, c e = a) ∧ ∀ e ∈ r.edges, c e = b := by
  induction p with
  | nil => exact ⟨_, .nil, .nil, true, true, rfl, by simp, by simp⟩
  | @cons u w v hadj q ih =>
    cases q with
    | nil => exact ⟨_, .cons hadj .nil, .nil, c s(u, w), true, rfl, by simp, by simp⟩
    | @cons _ w' _ hadj' q' =>
      by_cases hc : c s(u, w) = c s(w, w')
      · obtain ⟨m, q, r, a, b, hqr, hq, hr⟩ := ih (by simpa [colourChanges, hc] using h)
        cases q with
        | nil => exact ⟨w, .cons hadj .nil, r, c s(u, w), b, by simpa using hqr, by simp, hr⟩
        | @cons _ x _ hx q₁ =>
          rw [Walk.cons_append] at hqr
          obtain ⟨rfl, -⟩ := Walk.cons.inj hqr
          have ha : c s(w, x) = a := hq _ (by simp)
          refine ⟨m, .cons hadj (.cons hx q₁), r, a, b, by simpa using hqr, fun e he ↦ ?_, hr⟩
          rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · rw [hc, ha]
          · exact hq e he
      · have h0 : colourChanges c (Walk.cons hadj' q') = 0 := by
          have := h
          simp only [colourChanges, Walk.edges_cons, List.map_cons, List.tail_cons,
            List.zip_cons_cons, List.countP_cons] at this ⊢
          simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, ite_true] at this
          omega
        obtain ⟨b, hb⟩ := exists_colour_of_colourChanges_eq_zero c _ h0
        exact ⟨w, .cons hadj .nil, .cons hadj' q', c s(u, w), b, rfl, by simp, hb⟩

/-- The antipodes of the vertices of a walk form a walk along the antipodal edges. -/
@[category API, AMS 5]
theorem exists_antipodal_walk {x y : Fin n → Bool} (p : (hypercube n).Walk x y) :
    ∃ p' : (hypercube n).Walk (antipode x) (antipode y),
      ∀ e ∈ p'.edges, ∃ u v, s(u, v) ∈ p.edges ∧ e = s(antipode u, antipode v) := by
  refine ⟨p.map (antipodeHom n), fun e he ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ((p.edges_map (antipodeHom n)) ▸ he)
  induction f with
  | h u v => exact ⟨u, v, hf, rfl⟩

/-- A monochromatic walk between antipodal vertices contains a monochromatic path. -/
@[category API, AMS 5]
theorem exists_path_of_walk (c : Sym2 (Fin n → Bool) → Bool) {x y : Fin n → Bool}
    (hy : y = antipode x) (p : (hypercube n).Walk x y) (a : Bool) (h : ∀ e ∈ p.edges, c e = a) :
    ∃ (x : Fin n → Bool) (p : (hypercube n).Walk x (antipode x)),
      p.IsPath ∧ ∃ a, ∀ e ∈ p.edges, c e = a := by
  subst hy
  exact ⟨x, p.toPath, p.toPath.2, a, fun e he ↦ h e (p.edges_toPath_subset_edges he)⟩

/--
Norine's conjecture follows from the conjecture of Feder and Subi [FeSu13] that for every colouring
with two colours, antipodal or not, some two antipodal vertices are joined by a path that changes
colour at most once.

Let such a path from $x$ to its antipode $x'$ consist of a part from $x$ to $m$ in one colour and a
part from $m$ to $x'$ in the other colour. In an antipodal colouring the antipode of the second
part, which goes from $m'$ to $x$, has the first colour, so it continues the first part to a
monochromatic walk from $m'$ to $m$.
-/
@[category test, AMS 5]
theorem norine_of_colourChanges_le_one
    (h : ∀ (n : ℕ) (c : Sym2 (Fin n → Bool) → Bool),
      ∃ (x : Fin n → Bool) (p : (hypercube n).Walk x (antipode x)), colourChanges c p ≤ 1) :
    type_of% norine_conjecture := by
  intro n _ c hc
  obtain ⟨x, p, hp⟩ := h n c
  obtain ⟨m, q, r, a, b, rfl, hq, hr⟩ := exists_split_of_colourChanges_le_one c p hp
  by_cases hab : a = b
  · subst hab
    refine exists_path_of_walk c rfl (q.append r) a fun e he ↦ ?_
    rw [Walk.edges_append, List.mem_append] at he
    exact he.elim (hq e) (hr e)
  · have hr' := exists_antipodal_walk r
    rw [antipode_antipode] at hr'
    obtain ⟨r', hr'⟩ := hr'
    refine exists_path_of_walk c (antipode_antipode m).symm (r'.append q) a fun e he ↦ ?_
    rw [Walk.edges_append, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨y, z, hyz, rfl⟩ := hr' e he
      have h1 := hc y z (r.adj_of_mem_edges hyz)
      rw [hr _ hyz] at h1
      clear hq hr
      revert h1 hab
      generalize c s(antipode y, antipode z) = d
      revert a b d
      decide
    · exact hq e he

/-- A geodesic is a path, so the geodesic form implies Norine's conjecture. -/
@[category test, AMS 5]
theorem norine_of_geodesic (h : type_of% norine_conjecture.variants.geodesic) :
    type_of% norine_conjecture := by
  intro n hn c hc
  obtain ⟨x, p, -, a, ha⟩ := h n hn c hc
  exact exists_path_of_walk c rfl p a ha

end NorineAntipodalColouring
