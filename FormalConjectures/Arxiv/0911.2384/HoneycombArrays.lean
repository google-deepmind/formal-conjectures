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
# Twelve honeycomb arrays up to symmetry

A honeycomb array has one dot in each of $n$ consecutive rows in each of the three directions
of the hexagonal grid. All differences between distinct dots are distinct as ordered vectors.
Blackburn, Panoui, Paterson and Stinson conjecture that there are exactly twelve arrays up to
symmetry.

By Corollary 2 each array can be centered in a hexagon of radius $r$ with $2r+1$ dots.
In integer coordinates $x+y+z=0$ the rows in the three directions are the level sets of
$x,y,z$. After centering, the symmetries permute the coordinates and may negate all three.

*Reference:* S. R. Blackburn, A. Panoui, M. B. Paterson and D. R. Stinson,
[Honeycomb arrays](https://arxiv.org/abs/0911.2384), Corollary 2 and Conjecture 1.
-/

@[expose] public section

namespace Arxiv.«0911.2384»

/-- A centered array of radius $r$. Each coordinate takes all $2r+1$ values exactly once,
and no two ordered pairs of distinct dots have the same difference. -/
def IsHoneycomb (r : ℕ) (A : Finset (Fin 3 → ℤ)) : Prop :=
  A.card = 2 * r + 1 ∧
    (∀ p ∈ A, p 0 + p 1 + p 2 = 0) ∧
    (∀ i : Fin 3, A.image (fun p => p i) = Finset.Icc (-(r : ℤ)) (r : ℤ)) ∧
    ∀ p ∈ A, ∀ q ∈ A, ∀ u ∈ A, ∀ v ∈ A,
      p ≠ q → u ≠ v → p - q = u - v → p = u ∧ q = v

noncomputable instance (r : ℕ) (A : Finset (Fin 3 → ℤ)) : Decidable (IsHoneycomb r A) := by
  unfold IsHoneycomb
  infer_instance

/-- The images under the twelve symmetries fixing the center of the hexagonal grid. -/
def orbit (A : Finset (Fin 3 → ℤ)) : Set (Finset (Fin 3 → ℤ)) :=
  {B | ∃ σ : Equiv.Perm (Fin 3), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    B = A.image (fun p i => ε * p (σ i))}

/-- The identity symmetry fixes every array. -/
@[category API, AMS 5]
theorem mem_orbit (A : Finset (Fin 3 → ℤ)) : A ∈ orbit A := by
  refine ⟨Equiv.refl _, 1, Or.inl rfl, ?_⟩
  simp

/-- The one-dot array in Figure 7 has radius zero. -/
@[category test, AMS 5]
theorem origin : IsHoneycomb 0 {![0, 0, 0]} := by decide

/-- The empty configuration cannot supply the central row. -/
@[category test, AMS 5]
theorem empty_fails : ¬ IsHoneycomb 0 ∅ := by decide

/-- The three cyclic permutations of $(-1,0,1)$ form a triangle. -/
def triangle : Finset (Fin 3 → ℤ) :=
  {![-1, 0, 1], ![0, 1, -1], ![1, -1, 0]}

/-- The triangle is a radius-one honeycomb array. -/
@[category test, AMS 5]
theorem triangle_isHoneycomb : IsHoneycomb 1 triangle := by decide

/-- Swapping two coordinates and reversing all signs preserves the triangle. -/
@[category test, AMS 5]
theorem triangle_reflection :
    triangle.image (fun p i => -p (Equiv.swap (0 : Fin 3) 1 i)) = triangle := by decide

/-- These dots cover all rows, but the first three repeat the difference $(1,1,-2)$. -/
@[category test, AMS 5]
theorem repeated_difference :
    ¬ IsHoneycomb 2 {![-2, 0, 2], ![-1, 1, 0], ![0, 2, -2], ![1, -2, 1], ![2, -1, -1]} := by
  decide

/-- Conjecture 1. There are exactly twelve honeycomb arrays up to symmetry. -/
@[category research open, AMS 5]
theorem honeycomb_array_conjecture :
    (orbit '' {A | ∃ r : ℕ, IsHoneycomb r A}).ncard = 12 := by
  sorry

end Arxiv.«0911.2384»
