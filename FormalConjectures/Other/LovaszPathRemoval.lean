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
$k$-connected [Lo75], [Th83]. For $k = 1$, Tutte's theorem on peripheral cycles [Tu63, (2.3)]
shows that $3$-connectivity suffices [Kr, part (a)]. For $k = 2$, Kriesell [Kr01] proved that
$5$-connectivity suffices. Chen, Gould and Yu [CGY03, Theorem 8] proved the latter result
without requiring $P$ to be induced. The existence of $f(k)$ is open for every $k \ge 3$
[QY24], [LN26].

Kawarabayashi, Lee, Reed and Wollan [KLRW08, Theorem 1.3] proved the edge version. For some
$f(k) = O(k^4)$, any two vertices of an $f(k)$-connected graph $G$ are joined by an induced
path $P$ such that $G - E(P)$ is $k$-connected.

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

end LovaszPathRemoval
