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
# The Ruskey–Savage problem

Ruskey and Savage asked whether every matching of the hypercube $Q_n$, $n \ge 2$, extends to a
Hamiltonian cycle of $Q_n$ [RS93]. The question is open; it is known for perfect matchings [Fi07],
for $n \le 5$ [WZ18], for matchings with few edges [DF19] and for matchings using at most five
directions [FH26]. Every matching extends to a $2$-factor [Fi19] and to a cycle through at least
two thirds of the vertices [FM25].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/matchings_extends_to_hamilton_cycles_in_hypercubes)
* [RS93] Ruskey, F., Savage, C. (1993). "Hamilton cycles that extend transposition matchings in
  Cayley graphs of $S_n$." *SIAM J. Discrete Math.* 6, pp. 152--166.
* [Kr96] Kreweras, G. (1996). "Matchings and Hamiltonian cycles on hypercubes." *Bull. Inst.
  Combin. Appl.* 16, pp. 87--91.
* [Fi07] Fink, J. (2007). "Perfect matchings extend to Hamilton cycles in hypercubes."
  *J. Combin. Theory Ser. B* 97, pp. 1074--1076.
* [WZ18] Wang, F., Zhao, W. (2018). "Matchings extend to Hamiltonian cycles in 5-cube."
  *Discuss. Math. Graph Theory* 38, pp. 217--231.
* [DF19] Dvořák, T., Fink, J. (2019). "Gray codes extending quadratic matchings."
  *J. Graph Theory* 90, pp. 123--136.
* [Fi19] Fink, J. (2019). "Matchings extend into 2-factors in hypercubes." *Combinatorica* 39,
  pp. 77--84.
* [FM25] Fink, J., Mütze, T. (2025). "Matchings in hypercubes extend to long cycles."
  *SIAM J. Discrete Math.* 39, pp. 1826--1854.
  [arXiv:2401.01769](https://arxiv.org/abs/2401.01769)
* [FH26] Fink, J., Hotmar, V. (2026). "Matchings with five directions in hypercubes extend to
  Hamilton cycles and paths with prescribed ends." *Lecture Notes in Comput. Sci.*,
  pp. 258--269. [arXiv:2501.19029](https://arxiv.org/abs/2501.19029)
* [LW26] Lü, H., Wu, T. (2026). "On the complexity of extending prescribed linear forests to
  Hamiltonian cycles in hypercubes." [arXiv:2611.11476](https://arxiv.org/abs/2611.11476)
-/

@[expose] public section

open SimpleGraph

namespace RuskeySavage

/--
**The Ruskey–Savage problem.** Does every matching of the hypercube $Q_n$, $n \ge 2$, extend to
a Hamiltonian cycle of $Q_n$ [RS93]?
-/
@[category research open, question, AMS 5]
theorem ruskey_savage :
    ∀ n : ℕ, 2 ≤ n → ∀ M : (hypercube n).Subgraph, M.IsMatching →
      ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
        p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  sorry

/-- Every perfect matching of $Q_n$, $n \ge 2$, extends to a Hamiltonian cycle [Fi07]. This was
conjectured by Kreweras [Kr96]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000059"]
theorem ruskey_savage.variants.perfect (n : ℕ) (hn : 2 ≤ n) (M : (hypercube n).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  sorry

/-- The strong form of [Fi07]: every perfect matching of the complete graph on the vertices of
$Q_n$, $n \ge 2$, extends to a Hamiltonian cycle whose other edges are edges of $Q_n$
(see [FM25, Theorem 2]). -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000059"]
theorem ruskey_savage.variants.perfect_complete (n : ℕ) (hn : 2 ≤ n)
    (M : (⊤ : SimpleGraph (Fin n → Bool)).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ (a : Fin n → Bool) (p : (⊤ : SimpleGraph (Fin n → Bool)).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet ∧
        p.edgeSet \ M.edgeSet ⊆ (hypercube n).edgeSet := by
  sorry

/-- The answer is yes for $n \le 5$: the cases $n \le 4$ are due to Fink (see [LW26]) and the
case $n = 5$ to Wang and Zhao [WZ18]. -/
@[category research solved, AMS 5]
theorem ruskey_savage.variants.le_five (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 5)
    (M : (hypercube n).Subgraph) (hM : M.IsMatching) :
    ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  sorry

/-- Every matching of $Q_n$, $n \ge 2$, with at most $n^2/16 + n/4$ edges extends to a
Hamiltonian cycle [DF19]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000003"]
theorem ruskey_savage.variants.quadratic (n : ℕ) (hn : 2 ≤ n) (M : (hypercube n).Subgraph)
    (hM : M.IsMatching) (hcard : 16 * M.edgeSet.ncard ≤ n ^ 2 + 4 * n) :
    ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  sorry

/-- Every matching of $Q_n$, $n \ge 2$, whose edges use at most five directions extends to a
Hamiltonian cycle [FH26]. The proof is computer-assisted. -/
@[category research solved, AMS 5]
theorem ruskey_savage.variants.five_directions (n : ℕ) (hn : 2 ≤ n)
    (M : (hypercube n).Subgraph) (hM : M.IsMatching)
    (hdir : {i : Fin n | ∃ u v, M.Adj u v ∧ u i ≠ v i}.ncard ≤ 5) :
    ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  sorry

/-- Every matching of $Q_n$, $n \ge 2$, extends to a $2$-factor, that is, a spanning subgraph
in which every vertex has degree $2$ [Fi19]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000018"]
theorem ruskey_savage.variants.two_factor (n : ℕ) (hn : 2 ≤ n) (M : (hypercube n).Subgraph)
    (hM : M.IsMatching) :
    ∃ F : (hypercube n).Subgraph, F.IsSpanning ∧ (∀ v, (F.neighborSet v).ncard = 2) ∧
      M.edgeSet ⊆ F.edgeSet := by
  sorry

/-- Every matching of $Q_n$, $n \ge 2$, extends to a cycle of length at least $2^{n+1}/3$, that
is, through at least two thirds of the vertices [FM25, Theorem 6]. -/
@[category research solved, AMS 5]
theorem ruskey_savage.variants.long_cycle (n : ℕ) (hn : 2 ≤ n) (M : (hypercube n).Subgraph)
    (hM : M.IsMatching) :
    ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
      p.IsCycle ∧ M.edgeSet ⊆ p.edgeSet ∧ 2 ^ (n + 1) ≤ 3 * p.length := by
  sorry

end RuskeySavage
