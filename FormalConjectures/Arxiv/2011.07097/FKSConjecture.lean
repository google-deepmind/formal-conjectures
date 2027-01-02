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
# Some remarks on hypergraph matching and the Füredi-Kahn-Seymour conjecture

*Reference:* [arXiv:2011.07097](https://arxiv.org/abs/2011.07097)
**Some remarks on hypergraph matching and the Füredi-Kahn-Seymour conjecture**
by *Nikhil Bansal, David G. Harris*
-/

@[expose] public section

namespace Arxiv.«2011.07097»

/-- **Füredi-Kahn-Seymour conjecture** (primal form, Conjecture 1.1).
Let $E$ be a finite set of nonempty edges on a vertex type `V`, and let `x : Finset V → ℝ` be a
fractional matching, i.e. $x \ge 0$ on $E$ and $\sum_{e \ni v} x(e) \le 1$ for every vertex $v$.
Then for every weight function $w \ge 0$ on $E$ there is a matching $M \subseteq E$ (a family of
pairwise disjoint edges) with
$\sum_{e \in M} (|e| - 1 + 1/|e|) w(e) \ge \sum_{e \in E} w(e) \cdot x(e)$.

This is known for uniform hypergraphs, and for hypergraphs of rank at most $3$. -/
@[category research open, AMS 5]
theorem fks_conjecture {V : Type*} [DecidableEq V] (E : Finset (Finset V))
    (hE : ∀ e ∈ E, e.Nonempty) (x w : Finset V → ℝ)
    (hx : ∀ e ∈ E, 0 ≤ x e) (hw : ∀ e ∈ E, 0 ≤ w e)
    (hxv : ∀ v : V, ∑ e ∈ E with v ∈ e, x e ≤ 1) :
    ∃ M ⊆ E, (M : Set (Finset V)).PairwiseDisjoint id ∧
      ∑ e ∈ E, w e * x e ≤ ∑ e ∈ M, ((e.card : ℝ) - 1 + 1 / e.card) * w e := by
  sorry

end Arxiv.«2011.07097»
