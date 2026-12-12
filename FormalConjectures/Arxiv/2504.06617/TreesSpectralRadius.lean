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
# Trees with prescribed maximum degree and spectral radius

For a tree `T` with at least `3` vertices, `ρ(T)² / 4 + 1 < Δ(T) ≤ ρ(T)²`, where `ρ` is the
spectral radius and `Δ` the maximum degree. Dong and Zhang ask whether every integer `r` in this
range occurs as the maximum degree of a tree with spectral radius `α`, for every spectral radius
`α ≠ 1` of a nontrivial tree.

*Reference:* [arxiv/2504.06617](https://arxiv.org/abs/2504.06617)
**Trees with Prescribed Maximum Degree and Spectral Radius**
by *Fengming Dong, Ruixue Zhang*
-/

@[expose] public section

namespace Arxiv.«2504.06617»

open SimpleGraph

open scoped Classical in
/-- `α` is the spectral radius of `G`: the largest real root of the characteristic polynomial of
the adjacency matrix. -/
def IsSpectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) : Prop :=
  (G.adjMatrix ℝ).charpoly.IsRoot α ∧ ∀ μ : ℝ, (G.adjMatrix ℝ).charpoly.IsRoot μ → μ ≤ α

/-- The set of spectral radii of nontrivial trees. -/
def treeSpectralRadii : Set ℝ :=
  {α | ∃ (n : ℕ) (T : SimpleGraph (Fin n)), 2 ≤ n ∧ T.IsTree ∧ IsSpectralRadius T α}

open scoped Classical in
/-- Question of Dong and Zhang: for every spectral radius `α ≠ 1` of a nontrivial tree and every
integer `r` with `α² / 4 + 1 < r ≤ α²`, is there a tree with maximum degree `r` and spectral
radius `α`? -/
@[category research open, AMS 5]
theorem exists_tree_maxDegree_spectralRadius :
    ∀ α ∈ treeSpectralRadii \ {1}, ∀ r : ℕ, α ^ 2 / 4 + 1 < r → (r : ℝ) ≤ α ^ 2 →
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree ∧ T.maxDegree = r ∧ IsSpectralRadius T α := by
  sorry

end Arxiv.«2504.06617»
