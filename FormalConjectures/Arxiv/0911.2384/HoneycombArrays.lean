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

/-- Every honeycomb array has radius at most $41$, so it has at most $83$ dots.
Before this result, the best published bound was $r \le 643$: Blackburn, Etzion, Martin and
Paterson, [Two-dimensional patterns with distinct differences](https://arxiv.org/abs/0811.3832),
Corollary 12, as quoted in Section 4 of the reference above. To our knowledge this bound is
first presented in the formalization cited below (December 2026). The 2012 PhD thesis of
A. Panoui (*Wide-Sense Fingerprinting Codes and Honeycomb Arrays*, Royal Holloway, University of
London, February 2012,
[full text](https://repository.royalholloway.ac.uk/file/0069d024-bc20-0d25-c1ab-ce87655766f0/8/2012panouiaphd.pdf))
has since been consulted: on p. 119 it reports that honeycomb arrays do not exist for
$r \ge 664$, i.e. $r \le 663$, and on pp. 125-127 it completes the enumeration up to $r = 14$.
It contains no stronger upper bound.

A Lean 4 proof is in the public repository
[seryn33/honeycomb-arrays-lean](https://github.com/seryn33/honeycomb-arrays-lean) at commit
`9253a1a` (theorem `HoneycombArrays.radius_le_41`). Its registration on Palomar passed mechanical
verification and is pending editorial review; the Palomar link will be added through the
`formal_proof` attribute once the entry is published.

The work was assisted by AI models. -/
@[category research solved, AMS 5]
theorem honeycomb_array_conjecture.variants.radius_le_41 {r : ℕ} {A : Finset (Fin 3 → ℤ)}
    (h : IsHoneycomb r A) : r ≤ 41 := by
  sorry

/-- There are only finitely many honeycomb arrays up to symmetry. This is a formalization of
the published finiteness result of Blackburn, Etzion, Martin and Paterson,
[Two-dimensional patterns with distinct differences](https://arxiv.org/abs/0811.3832),
Corollary 12, which shows that there are finitely many honeycomb arrays, none with $1289$ or
more dots ($r \le 643$). It also follows from
`honeycomb_array_conjecture.variants.radius_le_41`.

A Lean 4 proof is in the public repository
[seryn33/honeycomb-arrays-lean](https://github.com/seryn33/honeycomb-arrays-lean) at commit
`9253a1a` (theorem `HoneycombArrays.finite_orbits`). Its registration on Palomar passed mechanical
verification and is pending editorial review; the Palomar link will be added through the
`formal_proof` attribute once the entry is published.

The work was assisted by AI models. -/
@[category research solved, AMS 5]
theorem honeycomb_array_conjecture.variants.finite :
    (orbit '' {A | ∃ r : ℕ, IsHoneycomb r A}).Finite := by
  sorry

/-- The twelve arrays of Figures 7 to 11 lie in twelve distinct orbits, so there are at least
twelve honeycomb arrays up to symmetry. This is a formalization of the twelve known examples
exhibited in Figures 7 to 11 of the reference above.

A Lean 4 proof is in the public repository
[seryn33/honeycomb-arrays-lean](https://github.com/seryn33/honeycomb-arrays-lean) at commit
`9253a1a` (theorem `HoneycombArrays.twelve_le_orbits`). Its registration on Palomar passed mechanical
verification and is pending editorial review; the Palomar link will be added through the
`formal_proof` attribute once the entry is published.

The work was assisted by AI models. -/
@[category research solved, AMS 5]
theorem honeycomb_array_conjecture.variants.twelve_le :
    12 ≤ (orbit '' {A | ∃ r : ℕ, IsHoneycomb r A}).ncard := by
  sorry

end Arxiv.«0911.2384»
