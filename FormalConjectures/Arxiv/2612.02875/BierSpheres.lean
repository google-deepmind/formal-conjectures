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
# The smallest nonpolytopal Bier spheres

Ferents and Limonchenko ask for the minimum dimension and the minimum number of
vertices of a nonpolytopal Bier sphere. The two minima are taken independently.

*Reference:* A. Ferents and I. Limonchenko, [An explicit example of a nonpolytopal
Bier sphere](https://arxiv.org/abs/2612.02875), equation (1.1) and Problem 2.8.
-/

@[expose] public section

namespace BierSpheres

/-- A nonempty proper simplicial complex on $d + 2$ labels gives a Bier sphere
of dimension $d$. A label whose singleton is absent is called a ghost. -/
structure Input (d : ℕ) where
  faces : Set (Finset (Fin (d + 2)))
  empty_mem : ∅ ∈ faces
  downward : IsLowerSet faces
  proper : Finset.univ ∉ faces

namespace Input

variable {d : ℕ} (K : Input d)

/-- The deleted join of $K$ and its Alexander dual. The two copies of the labels
are unprimed and primed, respectively. Mathlib omits the empty face. -/
def bier : PreAbstractSimplicialComplex (Fin (d + 2) ⊕ Fin (d + 2)) where
  faces := {s | s.Nonempty ∧ s.toLeft ∈ K.faces ∧ s.toRightᶜ ∉ K.faces ∧
    Disjoint s.toLeft s.toRight}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hL, hR, hdisj⟩
    refine ⟨hs, fun t hts ht ↦ ?_⟩
    have hleft := Finset.toLeft_subset_toLeft hts
    have hright := Finset.toRight_subset_toRight hts
    exact ⟨ht, K.downward hleft hL,
      fun h ↦ hR (K.downward (Finset.compl_subset_compl.mpr hright) h),
      hdisj.mono hleft hright⟩

/-- Only singleton faces count as vertices of the sphere. -/
def vertices : Set (Fin (d + 2) ⊕ Fin (d + 2)) :=
  {v | {v} ∈ K.bier.faces}

@[category API, AMS 52]
theorem inl_mem_vertices (i : Fin (d + 2)) :
    Sum.inl i ∈ K.vertices ↔ {i} ∈ K.faces := by
  constructor
  · exact fun h ↦ h.2.1
  · intro hi
    have hdual : (∅ : Finset (Fin (d + 2)))ᶜ ∉ K.faces := by simpa using K.proper
    exact ⟨Finset.singleton_nonempty _, hi, hdual, disjoint_bot_right⟩

@[category API, AMS 52]
theorem inr_mem_vertices (i : Fin (d + 2)) :
    Sum.inr i ∈ K.vertices ↔ {i}ᶜ ∉ K.faces := by
  constructor
  · exact fun h ↦ h.2.2.1
  · exact fun hi ↦ ⟨Finset.singleton_nonempty _, K.empty_mem, hi, disjoint_bot_left⟩

/-- The nonempty proper faces of a polytope, ordered by inclusion. -/
abbrev BoundaryFaces (P : Set (Fin (d + 1) → ℝ)) :=
  {F : Set (Fin (d + 1) → ℝ) // IsExposed ℝ P F ∧ F.Nonempty ∧ F ≠ P}

/-- The Bier sphere is polytopal if its face poset is isomorphic to the boundary
face poset of a convex $(d + 1)$-polytope. This forces the polytope to be simplicial. -/
def IsPolytopal : Prop :=
  ∃ V : Finset (Fin (d + 1) → ℝ),
    let P := convexHull ℝ (V : Set (Fin (d + 1) → ℝ))
    affineSpan ℝ P = ⊤ ∧ Nonempty (K.bier.faces ≃o BoundaryFaces P)

end Input

def minimum_dimension.answer : ℕ := sorry

/-- What is the minimum dimension of a nonpolytopal Bier sphere? -/
@[category research open, question value, AMS 52]
theorem minimum_dimension :
    IsLeast {d | ∃ K : Input d, ¬ K.IsPolytopal} minimum_dimension.answer := by
  sorry

def minimum_vertices.answer : ℕ := sorry

/-- What is the minimum number of vertices of a nonpolytopal Bier sphere? -/
@[category research open, question value, AMS 52]
theorem minimum_vertices :
    IsLeast {n | ∃ (d : ℕ) (K : Input d), ¬ K.IsPolytopal ∧ K.vertices.ncard = n}
      minimum_vertices.answer := by
  sorry

/-- Two copies of the nine-point affine plane give a nonpolytopal Bier sphere
of dimension $16$ with $36$ vertices.

C. Folkerts, [A nonpolytopal Bier sphere from two affine planes](https://github.com/caiusdfolkerts/bier-36),
Theorem 1, December 2026. See the
[Lean proof](https://github.com/caiusdfolkerts/bier-36/blob/050f57c92eab5df1ccba5e1969f6e729f9b127aa/SmallBier.lean#L34-L44).
For the earlier sign rank construction see C. Folkerts,
[Explicit nonpolytopal Bier spheres](https://doi.org/10.5281/zenodo.24166384), November 2026. -/
@[category research solved, AMS 52]
theorem minimum_dimension.variants.folkerts :
    ∃ K : Input 16, ¬ K.IsPolytopal ∧ K.vertices.ncard = 36 := by
  sorry

end BierSpheres
