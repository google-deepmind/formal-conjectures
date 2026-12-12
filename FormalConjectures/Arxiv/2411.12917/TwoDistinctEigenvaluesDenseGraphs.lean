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
# Graphs with bipartite complement that admit two distinct eigenvalues

For a graph `G` on `n` vertices, let `𝒮(G)` be the set of real symmetric `n × n` matrices `A` with
`A i j ≠ 0` if and only if `i j` is an edge of `G`, for `i ≠ j`, with arbitrary diagonal. Let `q(G)`
be the minimum number of distinct eigenvalues of a matrix in `𝒮(G)`. Fallat and Mojallal conjecture
that every graph on `n ≥ 3` vertices whose complement has at most `n - 3` edges satisfies
`q(G) = 2`. Barrett, Fallat, Furst, Nasserasr, Rooney and Tait prove it when the complement is
bipartite, and it is verified computationally for `n ≤ 8`.

*Reference:* [arxiv/2411.12917](https://arxiv.org/abs/2411.12917)
**Graphs with Bipartite Complement that Admit Two Distinct Eigenvalues**
by *Wayne Barrett, Shaun Fallat, Veronika Furst, Shahla Nasserasr, Brendan Rooney, Michael Tait*
-/

@[expose] public section

namespace Arxiv.«2411.12917»

/-- `A ∈ 𝒮(G)`: `A` is real symmetric and, off the diagonal, `A i j` is nonzero exactly when
`i` and `j` are adjacent in `G`. -/
def IsPatternMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)

/-- `q(G)`: the minimum number of distinct eigenvalues of a matrix in `𝒮(G)`. -/
noncomputable def q {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℝ, IsPatternMatrix G A ∧ (spectrum ℝ A).ncard = k}

/-- Conjecture 1.1 of Barrett–Fallat–Furst–Nasserasr–Rooney–Tait (Conjecture 1 of Fallat and
Mojallal): if `G` has `n ≥ 3` vertices and its complement has at most `n - 3` edges, then
`q(G) = 2`. -/
@[category research open, AMS 5 15]
theorem q_eq_two_of_few_complement_edges (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hG : Nat.card Gᶜ.edgeSet ≤ n - 3) : q G = 2 := by
  sorry

end Arxiv.«2411.12917»
