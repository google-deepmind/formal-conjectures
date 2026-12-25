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
# The Kaneko–Kano–Suzuki conjecture (2003)

Every proper edge-colouring of the complete graph $K_n$ with $n \ge 5$ contains
$\lfloor n/2 \rfloor$ pairwise edge-disjoint rainbow spanning trees (stated in this form as
Conjecture 3 of [GKMO21]; Conjecture 2 of [PS18] additionally asks for the trees to be
isomorphic).

Kaneko, Kano, and Suzuki proved that three such trees always exist for $n \ge 6$ (for $n < 6$
there are fewer than $3(n - 1)$ edges). The bound $\lfloor n/2 \rfloor$ is best possible by edge
counting. The case $n = 4$ fails for the proper $3$-edge-colouring whose colour classes are the
three perfect matchings. Pokrovskiy and Sudakov proved that a linear number of rainbow spanning
trees exists. The exact conjecture remains open.

*References:*
* [KKS03] A. Kaneko, M. Kano, and K. Suzuki, *Three edge-disjoint multicolored spanning trees in
  complete graphs*, preprint, 2003.
* [PS18] A. Pokrovskiy and B. Sudakov, *Linearly many rainbow trees in properly edge-coloured
  complete graphs*, J. Combin. Theory Ser. B **132** (2018), 134–156.
  [arXiv:1703.07301](https://arxiv.org/abs/1703.07301)
* [GKMO21] S. Glock, D. Kühn, R. Montgomery, and D. Osthus, *Decompositions into isomorphic rainbow
  spanning trees*, J. Combin. Theory Ser. B **146** (2021), 439–484, Conjecture 3.
  [arXiv:1903.04262](https://arxiv.org/abs/1903.04262)
-/

@[expose] public section

open SimpleGraph

namespace KanekoKanoSuzukiConjecture

/-- There exist `k` pairwise edge-disjoint rainbow spanning trees of `K_n` under `c`. -/
def HasDisjointRainbowSpanningTrees (n k : ℕ) {α : Type*}
    (c : (⊤ : SimpleGraph (Fin n)).EdgeLabeling α) : Prop :=
  ∃ T : Fin k → SimpleGraph (Fin n),
    (∀ i, IsRainbowSpanningTree c (T i)) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j)

/--
**The Kaneko–Kano–Suzuki conjecture (2003; [GKMO21, Conjecture 3]).**

For every $n \ge 5$ and every proper edge-colouring of $K_n$, there are $\lfloor n/2 \rfloor$
pairwise edge-disjoint rainbow spanning trees.
-/
@[category research open, AMS 5]
theorem kaneko_kano_suzuki_conjecture {n : ℕ} (hn : 5 ≤ n) {α : Type*}
    (c : (⊤ : SimpleGraph (Fin n)).EdgeLabeling α)
    (hc : (⊤ : SimpleGraph (Fin n)).IsProperEdgeColoring c) :
    HasDisjointRainbowSpanningTrees n (n / 2) c := by
  sorry

/-- Every proper edge-colouring of $K_n$ ($n \ge 1$) has at least one rainbow spanning tree
(any star). -/
@[category test, AMS 5]
theorem kaneko_kano_suzuki_one {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    (c : (⊤ : SimpleGraph (Fin n)).EdgeLabeling α)
    (hc : (⊤ : SimpleGraph (Fin n)).IsProperEdgeColoring c) :
    HasDisjointRainbowSpanningTrees n 1 c := by
  refine ⟨fun _ => starGraph ⟨0, hn⟩, fun _ => starGraph_isRainbowSpanningTree_top hc ⟨0, hn⟩, ?_⟩
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

/-- For $n = 4$, the matching colouring of $K_4$ admits no two edge-disjoint rainbow spanning
trees. -/
@[category test, AMS 5]
theorem not_kaneko_kano_suzuki_four :
    ¬ HasDisjointRainbowSpanningTrees 4 2 k4MatchingColoring := by
  sorry

end KanekoKanoSuzukiConjecture
