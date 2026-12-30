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
# Mathoverflow 511853

Let $S_n$ be the set of vertices and intersection points of the diagonals of a regular $n$-gon
centered at the origin in the complex plane. Can points of $S_n$ form a regular $n$-gon 
whose center is different from the origin?

*References:*
- [mathoverflow/511853](https://mathoverflow.net/questions/511853), asked by user
  [*Haoran Chen*](https://mathoverflow.net/users/115637/haoran-chen).
-/

@[expose] public section

namespace Mathoverflow511853

open Complex Real

/-- The vertices of a regular $n$-gon centered at $0$. -/
def vertices (n : ℕ) : Set ℂ := { exp (2 * π * I * k / n) | k : Fin n }

/-- The set of intersection points of two segments joining vertices of the regular $n$-gon,
where the four endpoints are pairwise distinct. Any such intersection is an intersection of
two diagonals. -/
def diagonalIntersections (n : ℕ) : Set ℂ :=
  { p : ℂ | ∃ (v1 v2 v3 v4 : ℂ), v1 ∈ vertices n ∧ v2 ∈ vertices n ∧ v3 ∈ vertices n ∧ v4 ∈ vertices n ∧
    [v1, v2, v3, v4].Nodup ∧
    p ∈ (convexHull ℝ ({v1, v2} : Set ℂ)) ∩ (convexHull ℝ ({v3, v4} : Set ℂ)) }

/-- The set $S_n$ of vertices and all intersection points of the diagonals. -/
def S_n (n : ℕ) : Set ℂ := vertices n ∪ diagonalIntersections n

/-- A finite set of points is the vertex set of a regular $n$-gon with centre $c$: there is some
$w \neq 0$ such that the points are $c + w \cdot \zeta^k$ for $k = 0, \dots, n-1$, where
$\zeta = \exp(2\pi i/n)$. -/
def IsRegularNGon (pts : Finset ℂ) (n : ℕ) (c : ℂ) : Prop :=
  ∃ w : ℂ, w ≠ 0 ∧ pts = (Finset.range n).image (fun k : ℕ => c + w * exp (2 * π * I * k / n))

/--
Is there some $n \geq 3$ such that the vertices and diagonal intersection points of a regular
$n$-gon contain the vertices of a regular $n$-gon whose centre differs from the centre of the
original $n$-gon?
-/
@[category research open, question, AMS 51]
theorem mathoverflow_511853 :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ pts : Finset ℂ, (↑pts : Set ℂ) ⊆ S_n n ∧
      ∃ c : ℂ, c ≠ 0 ∧ IsRegularNGon pts n c := by
  sorry

/-- The equilateral triangle has only three vertices, so it has no diagonal intersections. -/
@[category test, AMS 51]
theorem diagonalIntersections_three : diagonalIntersections 3 = ∅ := by
  classical
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨v1, v2, v3, v4, h1, h2, h3, h4, hnd, _⟩
  have hle : ([v1, v2, v3, v4].toFinset).card ≤ (vertices 3).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard
    · intro v hv
      simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · exact Set.finite_range _
  have hcard : ([v1, v2, v3, v4].toFinset).card = 4 := by
    rw [List.toFinset_card_of_nodup hnd]
    rfl
  have h3card : (vertices 3).ncard ≤ 3 := by
    change (Set.range (fun k : Fin 3 => exp (2 * π * I * k / (3 : ℕ)))).ncard ≤ 3
    calc
      _ ≤ (Set.univ : Set (Fin 3)).ncard := by
        simpa only [Set.image_univ] using
          Set.ncard_image_le (f := fun k : Fin 3 => exp (2 * π * I * k / (3 : ℕ)))
            (s := Set.univ) Set.finite_univ
      _ = 3 := by simp
  omega

end Mathoverflow511853
