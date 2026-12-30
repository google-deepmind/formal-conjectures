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
# Stable sets meeting every longest path of a digraph

Laborde, Payan and Xuong conjectured in 1982 that every finite digraph has a stable set which
meets every longest directed path [LPX83]. This is the case $q = 1$ of the Directed Path Partition
Conjecture [FADDO05]. Ai, Wang and Zhao disproved both in 2026, even for oriented graphs [AWZ26],
and ask two questions that remain open: whether a set inducing only short paths can always meet
every longest path, and how short the longest paths of a counterexample can be.

The conjecture holds for digraphs with a kernel (`exists_isStable_of_kernel` below), for symmetric
digraphs [LPX83] and for digraphs with stability number at most two [Ha04].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/stable_set_meeting_all_longest_directed_paths)
* [LPX83] Laborde, J. M., Payan, C., Xuong, N. H. (1983). "Independent sets and longest directed
  paths in digraphs." In *Graphs and other combinatorial topics (Prague, 1982)*, Teubner-Texte
  Math. 59, pp. 173--177.
* [Ha04] Havet, F. (2004). "Stable set meeting every longest path." *Discrete Math.* 289.
* [FADDO05] Frick, M., van Aardt, S., Dlamini, G., Dunbar, J., Oellermann, O. (2005). "The directed
  path partition conjecture." *Discuss. Math. Graph Theory* 25, pp. 331--343.
* [AWZ26] Ai, J., Wang, X., Zhao, R. (2026). "Counterexamples to the Laborde–Payan–Xuong Conjecture
  and the Directed Path Partition Conjecture."
  [arXiv:2611.36316](https://arxiv.org/abs/2611.36316)
-/

@[expose] public section

namespace Arxiv.«2611.36316»

variable {V : Type*}

/-- A directed path of `D`, given by the list of its vertices: a non-empty sequence of distinct
vertices with an arc from each vertex to the next. -/
def IsDipath (D : Digraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj

/-- The largest number of vertices on a directed path of `D` all of whose vertices lie in `A`,
that is, $\lambda(D[A])$; it is `0` if `A` is empty. -/
noncomputable def pathOrder (D : Digraph V) (A : Set V) : ℕ :=
  sSup {n | ∃ p, IsDipath D p ∧ (∀ v ∈ p, v ∈ A) ∧ p.length = n}

/-- A longest directed path of `D`. -/
def IsLongestDipath (D : Digraph V) (p : List V) : Prop :=
  IsDipath D p ∧ ∀ q, IsDipath D q → q.length ≤ p.length

/-- The set `A` has a vertex on every longest directed path of `D`. -/
def MeetsLongestDipaths (D : Digraph V) (A : Set V) : Prop :=
  ∀ p, IsLongestDipath D p → ∃ v ∈ p, v ∈ A

/-- A stable set of `D`: no arc joins two distinct vertices of it. Loops, which `Digraph` allows,
play no role here or in directed paths. -/
def IsStable (D : Digraph V) (S : Set V) : Prop :=
  S.Pairwise fun u v ↦ ¬ D.Adj u v

/-- The set in the definition of `pathOrder` is bounded, so `pathOrder` is a maximum. -/
@[category API, AMS 5]
theorem length_le_pathOrder [Finite V] {D : Digraph V} {A : Set V} {p : List V}
    (hp : IsDipath D p) (hA : ∀ v ∈ p, v ∈ A) : p.length ≤ pathOrder D A := by
  have := Fintype.ofFinite V
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨p, hp, hA, rfl⟩
  rintro _ ⟨q, hq, -, rfl⟩
  exact hq.2.1.length_le_card

@[category API, AMS 5]
theorem pathOrder_le {D : Digraph V} {A : Set V} {n : ℕ}
    (h : ∀ p, IsDipath D p → (∀ v ∈ p, v ∈ A) → p.length ≤ n) : pathOrder D A ≤ n := by
  apply csSup_le'
  rintro _ ⟨p, hp, hA, rfl⟩
  exact h p hp hA

/-- A longest directed path has `pathOrder D Set.univ` vertices. -/
@[category API, AMS 5]
theorem IsLongestDipath.length_eq [Finite V] {D : Digraph V} {p : List V}
    (hp : IsLongestDipath D p) : p.length = pathOrder D Set.univ :=
  le_antisymm (length_le_pathOrder hp.1 fun _ _ ↦ Set.mem_univ _)
    (pathOrder_le fun q hq _ ↦ hp.2 q hq)

/-- A set inducing paths of at most one vertex is stable. -/
@[category API, AMS 5]
theorem isStable_of_pathOrder_le_one [Finite V] {D : Digraph V} {A : Set V}
    (h : pathOrder D A ≤ 1) : IsStable D A := by
  intro u hu v hv huv hadj
  have := length_le_pathOrder (D := D) (A := A) (p := [u, v]) (by simp [IsDipath, huv, hadj])
    (by simp [hu, hv])
  simp at this
  omega

/-- If `D` has a kernel, that is, a stable set `N` such that every vertex outside `N` has an
out-neighbour in `N`, then `N` meets every longest directed path. -/
@[category test, AMS 5]
theorem exists_isStable_of_kernel {D : Digraph V} {N : Set V} (hN : IsStable D N)
    (hk : ∀ v ∉ N, ∃ w ∈ N, D.Adj v w) : ∃ S, IsStable D S ∧ MeetsLongestDipaths D S := by
  refine ⟨N, hN, fun p hp ↦ ?_⟩
  by_contra! hc
  obtain ⟨w, hw, hadj⟩ := hk _ (hc _ (List.getLast_mem hp.1.1))
  have hwp : w ∉ p := fun h ↦ hc w h hw
  have := hp.2 (p ++ [w]) ⟨by simp, by simp [List.nodup_append, hp.1.2.1]; grind,
    hp.1.2.2.append (by simp) (by simpa [List.getLast?_eq_getLast_of_ne_nil hp.1.1] using hadj)⟩
  simp at this

/--
For every $\ell \ge 28$ there is an oriented graph with $\ell(\ell + 3)$ vertices whose longest
directed paths have $\ell$ vertices and in which no stable set meets every longest directed path
[AWZ26, Theorem 1.3].
-/
@[category research solved, AMS 5]
theorem laborde_payan_xuong_conjecture.variants.oriented (l : ℕ) (hl : 28 ≤ l) :
    ∃ D : Digraph (Fin (l * (l + 3))), (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
      pathOrder D Set.univ = l ∧ ¬ ∃ S, IsStable D S ∧ MeetsLongestDipaths D S := by
  sorry

/--
**The Laborde–Payan–Xuong conjecture** [LPX83], refuted in [AWZ26]: every finite digraph has a
stable set which meets every longest directed path.
-/
@[category research solved, AMS 5]
theorem laborde_payan_xuong_conjecture :
    ¬ ∀ {V : Type} [Finite V] (D : Digraph V),
      ∃ S : Set V, IsStable D S ∧ MeetsLongestDipaths D S := by
  intro h
  obtain ⟨D, -, -, hD⟩ := laborde_payan_xuong_conjecture.variants.oriented 28 le_rfl
  exact hD (h D)

/--
**The Directed Path Partition Conjecture** [FADDO05], refuted in [AWZ26]: if the longest directed
paths of a finite digraph $D$ have $\lambda(D)$ vertices and $1 \le q \le \lambda(D) - 1$, then the
vertex set has a partition $(A, B)$ with $\lambda(D[A]) \le q$ and $\lambda(D[B]) \le \lambda(D) - q$.

The case $q = 1$ is the Laborde–Payan–Xuong conjecture. In fact every $q \ge 1$ fails for some
oriented graph [AWZ26, Theorem 1.5]. The Path Partition Conjecture for undirected graphs is not
affected.
-/
@[category research solved, AMS 5]
theorem directed_path_partition_conjecture :
    ¬ ∀ {V : Type} [Finite V] (D : Digraph V) (q : ℕ), 1 ≤ q → q < pathOrder D Set.univ →
      ∃ A : Set V, pathOrder D A ≤ q ∧ pathOrder D Aᶜ ≤ pathOrder D Set.univ - q := by
  refine fun h ↦ laborde_payan_xuong_conjecture fun {V} _ D ↦ ?_
  by_cases h1 : 1 < pathOrder D Set.univ
  · obtain ⟨A, hA, hB⟩ := h D 1 le_rfl h1
    refine ⟨A, isStable_of_pathOrder_le_one hA, fun p hp ↦ ?_⟩
    by_contra! hc
    have := length_le_pathOrder (A := Aᶜ) hp.1 hc
    have := hp.length_eq
    omega
  · refine ⟨Set.univ, isStable_of_pathOrder_le_one (by omega), fun p hp ↦ ?_⟩
    exact ⟨_, List.getLast_mem hp.1.1, Set.mem_univ _⟩

/--
Is there a constant $c$ such that every finite digraph $D$ has a set $A$ of vertices which meets
every longest directed path of $D$ and satisfies $\lambda(D[A]) \le c$? [AWZ26, Question 6.2]

For $c = 1$ this is the Laborde–Payan–Xuong conjecture, so such a $c$ is at least $2$.
-/
@[category research open, question, AMS 5]
theorem question_6_2 :
    ∃ c : ℕ, ∀ {V : Type} [Finite V] (D : Digraph V),
      ∃ A : Set V, pathOrder D A ≤ c ∧ MeetsLongestDipaths D A := by
  sorry

/-- The unknown of `question_6_4`. -/
def question_6_4.answer : ℕ := sorry

/--
What is the smallest $\ell$ for which some finite digraph whose longest directed paths have $\ell$
vertices has no stable set meeting all of them? [AWZ26, Question 6.4]

The answer is between $4$ and $26$ [AWZ26, Proposition 6.3 and Remark 6.1].
-/
@[category research open, question value, AMS 5]
theorem question_6_4 :
    IsLeast {l | ∃ (n : ℕ) (D : Digraph (Fin n)), pathOrder D Set.univ = l ∧
      ¬ ∃ S, IsStable D S ∧ MeetsLongestDipaths D S} question_6_4.answer := by
  sorry

/-- The unknown of `question_6_4.variants.oriented`. -/
def question_6_4.variants.oriented.answer : ℕ := sorry

/--
What is the smallest $\ell$ for which some finite oriented graph whose longest directed paths have
$\ell$ vertices has no stable set meeting all of them? [AWZ26, Question 6.4]

The answer is between $6$ and $28$ [AWZ26, Section 6].
-/
@[category research open, question value, AMS 5]
theorem question_6_4.variants.oriented :
    IsLeast {l | ∃ (n : ℕ) (D : Digraph (Fin n)), (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
      pathOrder D Set.univ = l ∧ ¬ ∃ S, IsStable D S ∧ MeetsLongestDipaths D S}
      question_6_4.variants.oriented.answer := by
  sorry

end Arxiv.«2611.36316»
