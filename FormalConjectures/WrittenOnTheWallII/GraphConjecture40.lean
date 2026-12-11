/-
Copyright 2025 The Formal Conjectures Authors.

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
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover

/-!
# Written on the Wall II - Conjecture 40

*References:*
- [DeLaVina] E. DeLaVina, [Written on the Wall II, Conjectures of
  Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
  (current PDF:
  [Conjecture 40](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=23)).
- [Ch26] Y. Chen, *Formalized Results on Written on the Wall II, Erdős Problems 561 and 719,
  Tree Hitting-Time Asymmetry, and OEIS A217785 in Lean 4*,
  [yingchen066/lhd-extremal-graphs-lean](https://github.com/yingchen066/lhd-extremal-graphs-lean)
  (2026), registered as
  [PALOMAR-2026-12-04-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture40

open SimpleGraph

section GeneralGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)

/--
WOWII [Conjecture 40](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a nontrivial connected graph `G` the size `f(G)` of a largest induced forest
satisfies `f(G) ≥ ceil((p(G) + b(G) + 1)/2)` where `p(G)` is the path cover
number and `b(G)` is the largest induced bipartite subgraph size.
-/
@[category research open, AMS 5]
theorem conjecture40 (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  sorry

/--
WOWII Conjecture 40 holds for every nontrivial connected graph with path cover number at most $1$
(i.e., every traceable graph), already noted in DeLaViña's March 6, 2004 comment [DeLaVina] and
formalized in [Ch26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]
theorem conjecture40.variants.pathCoverNumber_le_one (h_conn : G.Connected)
    (h_nontrivial : 1 < Fintype.card α) (hp : pathCoverNumber G ≤ 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  sorry

/--
WOWII Conjecture 40 holds unconditionally for every nontrivial Hamiltonian graph [Ch26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]
theorem conjecture40.variants.isHamiltonian (h_ham : G.IsHamiltonian)
    (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  sorry

/--
WOWII Conjecture 40 holds unconditionally for every nontrivial finite tree [Ch26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]
theorem conjecture40.variants.isTree (hT : G.IsTree)
    (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  sorry

/--
WOWII Conjecture 40 holds unconditionally for every nontrivial connected graph with at most
$|V(G)|$ edges, covering all finite trees and all connected unicyclic graphs [Ch26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]
theorem conjecture40.variants.unicyclic [DecidableRel G.Adj] (h_conn : G.Connected)
    (h_nontrivial : 1 < Fintype.card α) (hm : G.edgeFinset.card ≤ Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  sorry

/--
WOWII Conjecture 40 holds unconditionally for every nontrivial connected bipartite graph on
bipartition $V = A \sqcup B$ ($|A| \le |B|$) satisfying $p(G) \le |B| - |A| + 1$ [Ch26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]
theorem conjecture40.variants.bipartite_of_pathCover_le_diff (h_conn : G.Connected)
    (h_nontrivial : 1 < Fintype.card α) (A B : Finset α)
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hbip : G.IsBipartiteWith (A : Set α) (B : Set α))
    (hle : A.card ≤ B.card) (hp : pathCoverNumber G ≤ B.card - A.card + 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  sorry

end GeneralGraph

/--
WOWII Conjecture 40 holds unconditionally for all complete bipartite graphs $K_{m, n}$
($m, n \ge 1$) [Ch26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]
theorem conjecture40.variants.completeBipartite
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    [Nonempty W₁] [Nonempty W₂] :
    ⌈(((pathCoverNumber (completeBipartiteGraph W₁ W₂) : ℝ) +
        b (completeBipartiteGraph W₁ W₂) + 1) / 2)⌉ ≤
      (completeBipartiteGraph W₁ W₂).largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture40
