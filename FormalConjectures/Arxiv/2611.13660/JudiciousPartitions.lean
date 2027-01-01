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
# Judicious partitions of uniform hypergraphs

For a hypergraph $H$ and a set $X$ of vertices, let $d_H(X)$ be the number of edges of $H$ that
meet $X$. Bollobás and Thomason conjectured that every $r$-uniform hypergraph with $m$ edges has a
partition of its vertex set into $r$ classes $V_1, \dots, V_r$ with $d_H(V_i) \ge r m / (2 r - 1)$
for every $i$. The case $r = 2$ follows from the local optimality of a maximum cut, and Haslegrave
proved the case $r = 3$. The paper below proves the weaker bound $(11 - \sqrt{13}) m / 18$ for every
$r \ge 2$.

*Reference:* [arxiv/2611.13660](https://arxiv.org/abs/2611.13660)
**Judicious r-partitions of r-uniform hypergraphs**
-/

@[expose] public section

namespace Arxiv.«2611.13660»

/--
The conjecture of Bollobás and Thomason: every $r$-uniform hypergraph with $m$ edges has a
partition of its vertices into $r$ classes such that each class meets at least $r m / (2 r - 1)$
edges. Here the partition is given by a map `f : V → Fin r`, and class $i$ meets the edge $e$ if
$f(v) = i$ for some $v \in e$.
-/
@[category research open, AMS 5]
theorem bollobas_thomason {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (hr : 2 ≤ r)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r) :
    ∃ f : V → Fin r, ∀ i : Fin r,
      (r : ℝ) / (2 * r - 1) * E.card ≤ (E.filter fun e => ∃ v ∈ e, f v = i).card := by
  sorry

end Arxiv.«2611.13660»
