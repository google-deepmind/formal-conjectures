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
# Lovász's path removal conjecture

Lovász conjectured that there is a function $f$ such that any two vertices of an
$f(k)$-connected graph $G$ are joined by an induced path $P$ for which $G - V(P)$ is
$k$-connected [Lo75], [Th83]. The cases $k = 1$ and $k = 2$ are known, with $f(1) = 3$ and
$f(2) = 5$ [Kr01], [CGY03]; the existence of $f(k)$ is open for every $k \ge 3$ [QY24], [LN26].
Kawarabayashi, Lee, Reed and Wollan proved the weaker version in which only the edges of $P$
are deleted, with $f(k) = O(k^4)$ [KLRW08].

Kriesell distinguishes the versions with and without the requirement that $P$ be induced; the
induced version implies the other, and whether they are equivalent is open [Kr].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/lovasz_path_removal_conjecture)
* [Lo75] Lovász, L. (1975). Problem in *Recent Advances in Graph Theory* (ed. M. Fiedler),
  Academia, Prague.
* [Th83] Thomassen, C. (1983). "Graph decomposition with applications to subdivisions and path
  systems modulo k." *J. Graph Theory* 7, pp. 261--271.
* [Tu63] Tutte, W. T. (1963). "How to draw a graph." *Proc. London Math. Soc. (3)* 13,
  pp. 743--767.
* [Kr01] Kriesell, M. (2001). "Induced paths in 5-connected graphs." *J. Graph Theory* 36,
  pp. 52--58.
* [CGY03] Chen, G., Gould, R. J., Yu, X. (2003). "Graph connectivity after path removal."
  *Combinatorica* 23, pp. 185--203.
* [KLRW08] Kawarabayashi, K., Lee, O., Reed, B., Wollan, P. (2008). "A weaker version of Lovász'
  path removal conjecture." *J. Combin. Theory Ser. B* 98, pp. 972--979.
* [Kr] Kriesell, M. "Removable paths conjectures." Problem page,
  https://users.fmf.uni-lj.si/mohar/Problems/P0504Kriesell1.pdf
* [QY24] Qi, Y., Yan, J. (2024). "Removal paths avoiding vertices."
  [arXiv:2402.12639](https://arxiv.org/abs/2402.12639)
* [LN26] Liu, X., Ning, B. (2026). "Removable forests in k-connected and k-edge-connected
  graphs." [arXiv:2611.23647](https://arxiv.org/abs/2611.23647)
-/

@[expose] public section

open SimpleGraph

namespace LovaszPathRemoval

/--
**Lovász's path removal conjecture.** There is a function $f$ such that any two vertices $x, y$
of an $f(k)$-connected graph $G$ are joined by an induced path $P$ for which $G - V(P)$ is
$k$-connected [Lo75].
-/
@[category research open, AMS 5]
theorem lovasz_path_removal :
    ∃ f : ℕ → ℕ, ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsKConnected G (f k) → ∀ x y : V, ∃ P : G.Walk x y,
        P.IsPath ∧ P.toSubgraph.IsInduced ∧ IsKConnected (G.induce {v | v ∉ P.support}) k := by
  sorry

/-- The version without the requirement that the path be induced, as stated in [KLRW08]. It
follows from `lovasz_path_removal`; whether the two are equivalent is open [Kr]. -/
@[category research open, AMS 5]
theorem lovasz_path_removal.variants.not_induced :
    ∃ f : ℕ → ℕ, ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsKConnected G (f k) → ∀ x y : V, ∃ P : G.Walk x y,
        P.IsPath ∧ IsKConnected (G.induce {v | v ∉ P.support}) k := by
  sorry

/-- The case $k = 1$: in a $3$-connected graph any two vertices are joined by an induced path
whose removal leaves the graph connected. This follows from work of Tutte [Tu63]; see [Kr, part (a)]
and [Kr01]. -/
@[category research solved, AMS 5]
theorem lovasz_path_removal.variants.one (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 3) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.induce {v | v ∉ P.support}) 1 := by
  sorry

/-- The case $k = 2$: in a $5$-connected graph any two vertices are joined by an induced path
whose removal leaves the graph $2$-connected [Kr01]. The version without "induced" is
[CGY03, Theorem 8]. -/
@[category research solved, AMS 5]
theorem lovasz_path_removal.variants.two (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 5) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.induce {v | v ∉ P.support}) 2 := by
  sorry

/-- **The edge version.** There is a function $f$ such that any two vertices $x, y$ of an
$f(k)$-connected graph $G$ are joined by an induced path $P$ for which $G - E(P)$ is
$k$-connected; one can take $f(k) = O(k^4)$ [KLRW08]. This was conjectured by Kriesell. -/
@[category research solved, AMS 5]
theorem lovasz_path_removal.variants.edge_removal :
    ∃ f : ℕ → ℕ, ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      IsKConnected G (f k) → ∀ x y : V, ∃ P : G.Walk x y,
        P.IsPath ∧ P.toSubgraph.IsInduced ∧ IsKConnected (G.deleteEdges P.edgeSet) k := by
  sorry

end LovaszPathRemoval
