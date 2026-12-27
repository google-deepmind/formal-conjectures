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
# Representation numbers of word-representable graphs

Letters $x$ and $y$ alternate in a word $w$ if deleting all other letters from $w$ leaves
$xyxy\cdots$ or $yxyx\cdots$. A graph $G$ is $k$-representable if there is a word $w$ over its
vertices that contains each vertex exactly $k$ times, such that distinct vertices $x$ and $y$
are adjacent exactly when they alternate in $w$. The multiplicity $k$ is positive. A graph is
word-representable if it is $k$-representable for some $k$. Its representation number is the
least such $k$.

For $n \ge 2$, the crown graph $H_{n,n}$ with an extra vertex adjacent to all others has
$2n + 1$ vertices and representation number $n$ [KP08]. (For $n = 1$ this graph is the path
$P_3$, whose representation number is $2$.) Thus, on its odd orders $N \ge 5$, this
crown-plus-apex family attains $\lfloor N/2 \rfloor$. Every
non-complete word-representable graph on $n$ vertices is $2(n - \kappa)$-representable, where
$\kappa$ is its clique number [HKP16]. Exhaustive searches found no connected graph on $n$
vertices with $4 \le n \le 11$ whose representation number exceeds $\lfloor n/2 \rfloor$:
[AGKZ19] settled $4 \le n \le 9$, and computations reported in
[issue #10173](https://github.com/google-deepmind/formal-conjectures/issues/10173) extended this to
$n = 10$ and $n = 11$. For $n = 10$
([comment](https://github.com/google-deepmind/formal-conjectures/issues/10173#issuecomment-7717135795)),
of the 11,716,571 connected graphs, the maximum representation number is $4$ (attained by $117$
graphs; full distribution recorded in the comments of [OEIS A319490](https://oeis.org/A319490)).
For $n = 11$
([comment](https://github.com/google-deepmind/formal-conjectures/issues/10173#issuecomment-7745762318)),
of the 1,006,700,565 connected graphs, the maximum is $5$, uniquely attained by the crown graph
$H_{5,5}$ plus an apex; these results were verified via explicit uniform words, the CaDiCaL SAT
solver for all 34,152 graphs with representation number at least $4$, and consistency with
[OEIS A319489](https://oeis.org/A319489). Every bipartite graph on $N \ge 9$ vertices has
representation number at most
$\lceil N/4 \rceil$ [CD26].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Word-representable_graph)
- [AGKZ19] Akgün, Ö., Gent, I. P., Kitaev, S. and Zantema, H., *Solving computational problems in
  the theory of word-representable graphs*. J. Integer Seq. 22 (2019), Article 19.2.5.
- [CD26] Colbrook, M. J. and Drysdale, C., *Crown graphs maximise the representation number of
  bipartite graphs*. arXiv:2609.35842 (2026).
- [HKP16] Halldórsson, M. M., Kitaev, S. and Pyatkin, A., *Semi-transitive orientations and
  word-representable graphs*. Discrete Appl. Math. 201 (2016), 164-171.
- [Ki17] Kitaev, S., *A comprehensive introduction to the theory of word-representable graphs*.
  Developments in Language Theory, LNCS 10396 (2017), 36-67.
- [KP08] Kitaev, S. and Pyatkin, A., *On representable graphs*. J. Autom. Lang. Comb. 13 (2008),
  45-54.
-/

@[expose] public section

namespace WordRepresentableGraph

variable {V : Type*} [DecidableEq V]

/-- `G` is `k`-representable, for a positive multiplicity `k`: some word contains each vertex
exactly `k` times, and two distinct vertices are adjacent exactly when they alternate in the
word, that is, when the subword formed by their copies has no two equal consecutive letters.
The positivity requirement excludes the degenerate empty word at `k = 0`. -/
def IsKRepresentable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w : List V, 0 < k ∧ (∀ v, w.count v = k) ∧
    ∀ x y, x ≠ y → (G.Adj x y ↔ (w.filter fun z ↦ z = x ∨ z = y).IsChain (· ≠ ·))

/-- `G` is word-representable if it is `k`-representable for some `k`. -/
def IsWordRepresentable (G : SimpleGraph V) : Prop :=
  ∃ k, IsKRepresentable G k

/-- Even on an empty vertex type the empty word cannot witness multiplicity zero. -/
@[category test, AMS 5 68]
theorem not_isKRepresentable_zero (G : SimpleGraph V) : ¬ IsKRepresentable G 0 := by
  rintro ⟨_, hk, _⟩
  exact (Nat.lt_irrefl 0) hk

/-- The empty graph on no vertices admits the empty word at every positive multiplicity. -/
@[category test, AMS 5 68]
theorem isKRepresentable_of_isEmpty [IsEmpty V] (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    IsKRepresentable G k :=
  ⟨[], hk, fun v => isEmptyElim v, fun x => isEmptyElim x⟩

/-- Sanity check: the $4$-cycle $0 - 1 - 2 - 3 - 0$ is represented by the word
$0\,1\,3\,0\,2\,3\,1\,2$ [Ki17]. -/
@[category test, AMS 5 68]
theorem isKRepresentable_cycleGraph_four : IsKRepresentable (SimpleGraph.cycleGraph 4) 2 := by
  refine ⟨[0, 1, 3, 0, 2, 3, 1, 2], by norm_num, by decide, ?_⟩
  decide

/--
Are there graphs on $n$ vertices whose representation requires more than $\lfloor n/2 \rfloor$
copies of each letter [Ki17]? We ask for a word-representable graph on $n \ge 4$ vertices that is
not $\lfloor n/2 \rfloor$-representable. Small cases are excluded because the edgeless graphs on
$2$ and $3$ vertices already need $2$ copies.
-/
@[category research open, question, AMS 5 68]
theorem representation_number_gt_half :
    ∃ n ≥ 4, ∃ G : SimpleGraph (Fin n),
      IsWordRepresentable G ∧ ¬ IsKRepresentable G (n / 2) := by
  sorry

end WordRepresentableGraph
