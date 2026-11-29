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
# Written on the Wall II - Conjecture 421c

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
- [A. Manrique de Lara Martín, Graffiti.pc Conjectures 421b and 421c are true (2026)](https://doi.org/10.5281/zenodo.24652040)
  proves the conjecture, with a Lean proof.
- B. Bollobás and E. J. Cockayne, *Graph-theoretic parameters concerning domination,
  independence, and irredundance*, J. Graph Theory 3 (1979) 241–249. The proof follows
  their argument.

The source statement, announced on 8 December 2010, is: "Let G be a connected graph on
n > 3 vertices and M_λ the vertices of maximum local independence. Then
i(G) ≤ γ(G)(|N[M_λ]| - 3)."

Here $i(G)$ is the independent domination number and $\gamma(G)$ the domination number.
The local independence of $v$ is $\lambda(v) = \alpha(G[N(v)])$ (WOWII definition 4),
$\lambda = \max_v \lambda(v)$ and $M_\lambda = \{v : \lambda(v) = \lambda\}$. For a set $X$
of vertices, $N[X] = X \cup N(X)$ is its closed neighbourhood (WOWII definition 54).

The conjecture is true. Take a minimum dominating set $S$ and a maximal independent subset
$I$ of $S$. Each vertex $s$ of $S \setminus I$ needs at most $\lambda(s) - 1$ further
vertices to extend $I$ to an independent dominating set, so $i(G) \le \gamma(G)(\lambda - 1)$.
This settles the case $|N[M_\lambda]| \ge \lambda + 2$. If $|N[M_\lambda]| = \lambda + 1$, then
$M_\lambda$ is a single vertex, $\lambda \ge 3$, and choosing $I$ to contain that vertex gives
$i(G) \le \gamma(G)(\lambda - 2)$. In both cases
$i(G) \le 1 + (\gamma(G) - 1)(|N[M_\lambda]| - 3)$.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture421c

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `λ(G) = max_v λ(v)`, where `λ(v) = α(G[N(v)])`. -/
noncomputable def lambdaMax : ℕ := univ.sup (fun v => G.indepNeighborsCard v)

/-- `M_λ`: the vertices `v` with `λ(v) = λ(G)`. -/
noncomputable def Mlambda : Finset V :=
  univ.filter (fun v => G.indepNeighborsCard v = lambdaMax G)

/-- The closed neighbourhood `N[S] = S ∪ N(S)` of a set of vertices. -/
def closedNbhd (S : Finset V) : Finset V :=
  S ∪ univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 421c](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/):
if $G$ is a connected graph on $n > 3$ vertices, then
$i(G) \le \gamma(G)(|N[M_\lambda]| - 3)$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://zenodo.org/records/24652040/files/GraphConjecture421bc.lean"]
theorem conjecture421c (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    (G.indepDominationNumber : ℤ) ≤
      (G.dominationNumber : ℤ) * (((closedNbhd G (Mlambda G)).card : ℤ) - 3) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
A stronger form of WOWII Conjecture 421c:
$i(G) \le 1 + (\gamma(G) - 1)(|N[M_\lambda]| - 3)$
for every connected graph $G$ on $n > 3$ vertices.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://zenodo.org/records/24652040/files/GraphConjecture421bc.lean"]
theorem conjecture421c.variants.strong (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    G.indepDominationNumber ≤
      1 + (G.dominationNumber - 1) * ((closedNbhd G (Mlambda G)).card - 3) := by
  sorry

-- Sanity checks

/-- In the path $0 - 1 - 2 - 3$, $N[\{1\}] = \{0, 1, 2\}$. -/
@[category test, AMS 5]
example : closedNbhd
    (SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)} : SimpleGraph (Fin 4)) {1} =
      {0, 1, 2} := by
  decide

/-- In the path $0 - 1 - 2 - 3$, $N[\{0, 3\}] = V$. -/
@[category test, AMS 5]
example : closedNbhd
    (SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)} : SimpleGraph (Fin 4)) {0, 3} =
      Finset.univ := by
  decide

end WrittenOnTheWallII.GraphConjecture421c
