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
# Written on the Wall II - Conjecture 421b

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
- [A. Manrique de Lara Martín, Graffiti.pc Conjectures 421b and 421c are true (2026)](https://doi.org/10.5281/zenodo.24652040)
  proves the conjecture, with a Lean proof.
- B. Bollobás and E. J. Cockayne, *Graph-theoretic parameters concerning domination,
  independence, and irredundance*, J. Graph Theory 3 (1979) 241–249. The proof follows
  their argument.

The source statement, announced on 8 December 2010, is: "Let G be a connected graph on
n > 3 vertices and M_λ the vertices of maximum local independence. Then
i(G) ≤ γ(G)*FLOOR[0.5|N_max(e)| - 1]." The set $M_\lambda$ is named but not used.

Here $i(G)$ is the independent domination number, $\gamma(G)$ the domination number and,
for an edge $e = uv$, $N(e)$ is the set of vertices adjacent to $u$ or to $v$ (WOWII
definition 28). Since $u$ and $v$ are adjacent, $N(e) = N(u) \cup N(v)$ contains both.
$|N_{\max}(e)|$ is the maximum of $|N(e)|$ over the edges.

The conjecture is true. Write $\varepsilon = |N_{\max}(e)|$. Take a minimum dominating set
$S$ and a maximal independent subset $I$ of $S$, chosen greedily by non-increasing degree.
Each vertex of $S \setminus I$ needs at most $\lfloor \varepsilon / 2 \rfloor - 1$ further
vertices to extend $I$ to an independent dominating set. Since $\varepsilon \ge 4$ when
$n > 3$, this gives the stronger bound
$i(G) \le 1 + (\gamma(G) - 1)(\lfloor \varepsilon / 2 \rfloor - 1)$.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture421b

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `ε(G)`: the maximum over edges `uv` of `|N(u) ∪ N(v)|` (this set contains `u` and `v`),
and `0` if there are no edges. -/
def edgeNbhdMax : ℕ :=
  ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).sup
    (fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card)

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 421b](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/):
if $G$ is a connected graph on $n > 3$ vertices, then
$i(G) \le \gamma(G) \cdot \lfloor |N_{\max}(e)| / 2 - 1 \rfloor$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://zenodo.org/records/24652040/files/GraphConjecture421bc.lean"]
theorem conjecture421b (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    (G.indepDominationNumber : ℤ) ≤
      (G.dominationNumber : ℤ) * ⌊((edgeNbhdMax G : ℚ) / 2 - 1)⌋ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
A stronger form of WOWII Conjecture 421b:
$i(G) \le 1 + (\gamma(G) - 1)(\lfloor |N_{\max}(e)| / 2 \rfloor - 1)$
for every connected graph $G$ on $n > 3$ vertices.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://zenodo.org/records/24652040/files/GraphConjecture421bc.lean"]
theorem conjecture421b.variants.strong (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    G.indepDominationNumber ≤ 1 + (G.dominationNumber - 1) * (edgeNbhdMax G / 2 - 1) := by
  sorry

-- Sanity checks

/-- In the path $0 - 1 - 2 - 3$, the middle edge has $N(e) = \{0, 1, 2, 3\}$. -/
@[category test, AMS 5]
example : edgeNbhdMax
    (SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)} : SimpleGraph (Fin 4)) = 4 := by
  decide

/-- In $K_4$, every edge has $N(e) = V$. -/
@[category test, AMS 5]
example : edgeNbhdMax (⊤ : SimpleGraph (Fin 4)) = 4 := by
  decide

/-- A graph without edges has `edgeNbhdMax = 0`. -/
@[category test, AMS 5]
example : edgeNbhdMax (⊥ : SimpleGraph (Fin 3)) = 0 := by
  decide

end WrittenOnTheWallII.GraphConjecture421b
