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
# Identifying codes of the hexagonal grid

An *identifying code* of a graph is a dominating set `C` such that the sets $N[v] \cap C$, with
$N[v]$ the closed neighborhood of `v`, are pairwise distinct. The minimum density of an identifying
code is known to be $1/4$ for the triangular grid and $7/20$ for the square grid. For the hexagonal
grid it is open, and lies between $5/12$ and $53/126$.

The hexagonal grid is modelled as the brick wall on $\mathbb{Z} \times \mathbb{Z}$: each vertex is
adjacent to its two horizontal neighbors, and $(i, j)$ is adjacent to $(i, j + 1)$ when $i + j$ is
even. The density of a code is the upper limit of its density in the square boxes $[-n, n]^2$.

*Reference:* [arxiv/2610.32192](https://arxiv.org/abs/2610.32192)
**Identifying codes of Archimedean grids**
by *Rudini Sampaio*
-/

@[expose] public section

namespace Arxiv.«2610.32192»

open Filter

/-- The hexagonal grid in the brick-wall representation on $\mathbb{Z} \times \mathbb{Z}$. -/
def hexGrid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q =>
    (q.2 = p.2 ∧ q.1 = p.1 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ Even (p.1 + p.2))

/-- The closed neighborhood of a vertex of the hexagonal grid. -/
def closedNbhd (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  insert v (hexGrid.neighborSet v)

/-- A set `C` of vertices is an identifying code of the hexagonal grid if it dominates every
vertex and the sets $N[v] \cap C$ are pairwise distinct. -/
def IsIdentifyingCode (C : Set (ℤ × ℤ)) : Prop :=
  (∀ v, (closedNbhd v ∩ C).Nonempty) ∧
    ∀ u v, closedNbhd u ∩ C = closedNbhd v ∩ C → u = v

/-- The upper density of a set `C` of vertices, measured in the boxes $[-n, n]^2$. -/
noncomputable def upperDensity (C : Set (ℤ × ℤ)) : ℝ :=
  limsup (fun n : ℕ =>
    ((C ∩ (Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n)).ncard : ℝ) / (2 * n + 1) ^ 2) atTop

/-- The minimum density of an identifying code of the hexagonal grid. -/
noncomputable def hex_grid_identifying_code_density.answer : ℝ := sorry

/--
**Minimum density of an identifying code of the hexagonal grid.** What is the infimum of the
densities of identifying codes of the hexagonal grid? It is at least $5/12$ and at most $53/126$.
-/
@[category research open, question value, AMS 5]
theorem hex_grid_identifying_code_density :
    sInf {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} =
      hex_grid_identifying_code_density.answer := by
  sorry

end Arxiv.«2610.32192»
