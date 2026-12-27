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
# Mathoverflow 26890: $k$-edge-connected graphs and $k$-trail-ordered graphs

A graph is $k$-trail-ordered if for every list $v_0, \ldots, v_k$ of $k + 1$ distinct vertices
there is a trail (a walk with no repeated edges) that visits $v_0, \ldots, v_k$ in order, as a
subsequence of the vertices of the trail. Is every $k$-edge-connected graph $k$-trail-ordered?
Let $f(k)$ be the least edge-connectivity that guarantees this. Whitney's theorem gives
$f(2) = 2$, and $f(3) = 3$ is known. A result of Okamura gives $f(k) = k$ for even $k$, hence
$f(k) \le k + 1$ for odd $k$. An August 2026 edit of the question notes that another theorem of
Okamura implies $f(5) = 5$, so the problem remains open for odd $k \ge 7$.

We formalize the remaining question: for every odd $k \ge 7$, is every $k$-edge-connected graph
$k$-trail-ordered? Graphs are not assumed finite.

*References:*
- [mathoverflow/26890](https://mathoverflow.net/questions/26890)
-/

@[expose] public section

namespace Mathoverflow26890

open SimpleGraph

/-- A graph is $k$-trail-ordered if for every list $v_0, \ldots, v_k$ of $k + 1$ distinct
vertices there is a trail that visits $v_0, \ldots, v_k$ in order. -/
def IsTrailOrdered {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : Fin (k + 1) → V, Function.Injective v →
    ∃ (a b : V) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn v).Sublist w.support

/-- For every odd $k \ge 7$, is every $k$-edge-connected graph $k$-trail-ordered? -/
@[category research open, question, AMS 5]
theorem mathoverflow_26890 :
    ∀ k : ℕ, Odd k → 7 ≤ k →
      ∀ (V : Type*) (G : SimpleGraph V), G.IsEdgeConnected k → IsTrailOrdered G k := by
  sorry

end Mathoverflow26890
