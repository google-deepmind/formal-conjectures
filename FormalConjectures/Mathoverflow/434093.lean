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
# Mathoverflow 434093

Keller's conjecture concerns tilings of $\mathbb{R}^n$ by translates of the unit cube.
This question asks for the analogous statement without requiring the cubes to be translates of
one another. If $\mathbb{R}^n$ is covered by sets isometric to $[0,1]^n$ with pairwise disjoint
interiors, must two of them share a complete $(n-1)$-dimensional face?

Counterexamples to the original Keller conjecture give negative answers for $n\ge 8$, so the
interesting dimensions are $1\le n\le 7$.

*References:*
- [mathoverflow/434093](https://mathoverflow.net/questions/434093), asked by user
  [*Saúl RM*](https://mathoverflow.net/users/172802/sa%c3%bal-rm).
-/

@[expose] public section

namespace Mathoverflow434093

/-- Euclidean space of dimension $n$. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The standard unit cube $[0,1]^n$. -/
def unitCube (n : ℕ) : Set (E n) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The facet of the standard unit cube on which coordinate $i$ is fixed to $0$ or $1$. -/
def unitFacet (n : ℕ) (i : Fin n) (upper : Bool) : Set (E n) :=
  {x | x ∈ unitCube n ∧ x i = if upper then 1 else 0}

/-- A set $F$ is a facet of $C$ if an isometry from the standard unit cube onto $C$ carries
one of the standard facets onto $F$. -/
def IsFacet {n : ℕ} (C F : Set (E n)) : Prop :=
  ∃ (e : unitCube n ≃ᵢ C) (i : Fin n) (upper : Bool),
    F = (fun x : unitCube n => (e x : E n)) '' {x | (x : E n) ∈ unitFacet n i upper}

/-- In every dimension $1\le n\le 7$, does every covering of $\mathbb{R}^n$ by sets isometric
to the unit cube, with pairwise disjoint interiors, contain two distinct cubes sharing a
complete facet? -/
@[category research open, question, AMS 5 52]
theorem mathoverflow_434093 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ∀ T : Set (Set (E n)),
      (∀ C ∈ T, Nonempty (unitCube n ≃ᵢ C)) →
      (⋃ C ∈ T, C) = Set.univ →
      T.Pairwise (fun C D => Disjoint (interior C) (interior D)) →
      ∃ C ∈ T, ∃ D ∈ T, C ≠ D ∧ ∃ F : Set (E n), IsFacet C F ∧ IsFacet D F := by
  sorry

end Mathoverflow434093
