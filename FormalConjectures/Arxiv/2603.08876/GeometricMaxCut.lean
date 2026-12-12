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
# Max-Cut with geometrically decreasing edge weights

Order the edges of the complete graph `K_n` on `{1, …, n}` lexicographically. Give the `i`-th edge
weight `r ^ (N - i)`, where `N = n (n - 1) / 2`, and let `1 < r < 2`. The cut `C_k` that separates
`{1, …, k}` from `{k + 1, …, n}` is called isolated. The paper conjectures that for `n ≥ 7` the
cut of maximum weight among all `2 ^ (n - 1)` cuts is always an isolated cut. It checks this by
computer for `n ≤ 21`, and shows that `n = 4, 5, 6` have counterexamples.

*Reference:* [arxiv/2603.08876](https://arxiv.org/abs/2603.08876)
**Hierarchical threshold structure in Max-Cut with geometric edge weights**
by *Nevena Marić*
-/

@[expose] public section

namespace Arxiv.«2603.08876»

/-- The number of edges of `K_n` that come after the edge `{i, j}` in the lexicographic order. -/
def edgesAfter (n : ℕ) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ toLex (i, j) < toLex p).card

/-- The weight of the cut `(S, Sᶜ)`: the sum of `r ^ (edgesAfter i j)` over all edges `{i, j}` with
`i < j` that have one end in `S` and the other outside. This is the weight `r ^ (N - i)` of the
`i`-th edge. -/
noncomputable def cutWeight (n : ℕ) (r : ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ ((p.1 ∈ S) ≠ (p.2 ∈ S)),
    r ^ edgesAfter n p.1 p.2

/-- The isolated cut `C_k`, which puts the first `k` vertices on one side. -/
def isolatedCut (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < k

/-- A maximum-weight cut can always be taken to be an isolated cut `C_k` when `n ≥ 7` and
`1 < r < 2`. The paper states the finer claim that `C_k` is optimal for `r` between the thresholds
`r_k(n)` and `r_{k - 1}(n)`. This is the consequence that some `C_k` with `1 ≤ k < n` is optimal. -/
@[category research open, AMS 5 90]
theorem isolated_cut_optimal (n : ℕ) (hn : 7 ≤ n) (r : ℝ) (hr : r ∈ Set.Ioo 1 2) :
    ∃ k, 1 ≤ k ∧ k < n ∧
      ∀ S : Finset (Fin n), cutWeight n r S ≤ cutWeight n r (isolatedCut n k) := by
  sorry

end Arxiv.«2603.08876»
