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
# Mathoverflow 19944

Mary Ellen Rudin (1958) constructed a $14$-vertex, $41$-facet unshellable geometric triangulation of
a tetrahedron whose symmetry group (improper cyclic of order $4$, rotational subgroup of order $2$)
distinguishes a pair of opposite edges. Does a regular tetrahedron admit an unshellable geometric
triangulation invariant under the action of its orientation-preserving rotational symmetry group
$T_{12} \cong A_4$?

The question was posed on March 31, 2010, and edited on April 1, 2010 to add a remark on R. H. Bing
(1964); a comment by Joseph Malkevitch noted Frank H. Lutz's $9$-vertex, $18$-facet non-shellable
simplicial $3$-ball (which carries a $C_2$ involution). The answer is affirmative: the regular
tetrahedron $\Delta^3$ admits an explicit $27$-vertex, $116$-facet $A_4$-invariant geometric
triangulation over $\frac{1}{24}\mathbb{Z}^4$ with zero free boundary facets (every facet meets
$\partial \Delta^3$ in at most one triangle, whose opposite apex also lies on $\partial \Delta^3$),
certified unshellable by a general purely combinatorial strong non-shellability criterion. Whether
an unshellable triangulation exists under the full $24$-element achiral tetrahedral group
$T_d \cong S_4$ remains open.

*Reference:* [mathoverflow/19944](https://mathoverflow.net/questions/19944) asked by
[*X.M. Du*](https://mathoverflow.net/users/3926/x-m-du)
-/

@[expose] public section

namespace Mathoverflow19944

open Set

/-- Ambient points in `ℝ⁴`, containing the regular tetrahedron `stdSimplex ℝ (Fin 4)`. -/
abbrev Point := Fin 4 → ℝ

/-- A maximal 3-simplex represented by its 4-element vertex set. -/
abbrev Tetrahedron := Finset Point

open Classical in
/-- The tetrahedra fill `stdSimplex ℝ (Fin 4)` and meet along common faces. -/
def IsTriangulation (facets : Finset Tetrahedron) : Prop :=
  (∀ s ∈ facets, s.card = 4 ∧ AffineIndependent ℝ (fun x : s ↦ x.val)) ∧
  (∀ s ∈ facets, ∀ t ∈ facets,
    convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
      convexHull ℝ (↑(s ∩ t) : Set Point)) ∧
  (⋃ s ∈ facets, convexHull ℝ (s : Set Point)) = stdSimplex ℝ (Fin 4)

/-- A shelling of a finite pure 3-dimensional complex orders its maximal simplices so that each new
simplex intersects the union of all earlier simplices in a nonempty union of 3-vertex faces. -/
def IsShellable {α : Type*} [DecidableEq α] (facets : Finset (Finset α)) : Prop :=
  ∃ e : Fin facets.card ≃ facets,
    ∀ i j : Fin facets.card, i < j →
      ∃ k : Fin facets.card, k < j ∧
        ((e i).val ∩ (e j).val) ⊆ ((e k).val ∩ (e j).val) ∧
        ((e k).val ∩ (e j).val).card = 3

/-- The 3-element subsets (triangular faces) of a finite vertex set. -/
def faces3 {α : Type*} [DecidableEq α] (s : Finset α) : Finset (Finset α) :=
  s.powersetCard 3

/-- The mod-2 boundary of a finite family of 3-simplices: all 3-element subsets contained in
exactly one member of `U`. -/
def mod2Boundary {α : Type*} [DecidableEq α] (U : Finset (Finset α)) : Finset (Finset α) :=
  (U.biUnion faces3).filter fun F ↦ (U.filter fun s ↦ F ⊆ s).card = 1

set_option linter.style.formal_proof_palomar false in
/--
Affirmative answer to [mathoverflow/19944](https://mathoverflow.net/questions/19944): the regular
tetrahedron `stdSimplex ℝ (Fin 4)` admits an unshellable geometric triangulation invariant under the
full orientation-preserving tetrahedral rotation group `T₁₂ ≅ A₄` of even coordinate permutations.
-/
@[category research solved, question, AMS 52 57, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-19944/blob/9380feb7917997d65e9cd68d0d707320e259cc63/Mathoverflow19944.lean#L4944"]
theorem mathoverflow_19944 :
    open Classical in
    ∃ facets : Finset Tetrahedron, IsTriangulation facets ∧
      (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 →
        ∀ s ∈ facets, s.image (fun x i ↦ x (g.symm i)) ∈ facets) ∧
      ¬ IsShellable facets := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Quantitative strong non-shellability: `stdSimplex ℝ (Fin 4)` admits an explicit `27`-vertex,
`116`-facet `A₄`-invariant geometric triangulation with at most one boundary triangle per facet and
every opposite apex lying in another boundary triangle, hence `¬ IsShellable`.
-/
@[category research solved, AMS 52 57, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-19944/blob/9380feb7917997d65e9cd68d0d707320e259cc63/Mathoverflow19944.lean#L4925"]
theorem mathoverflow_19944.variants.strong :
    open Classical in
    ∃ facets : Finset Tetrahedron,
      IsTriangulation facets ∧
      facets.card = 116 ∧
      (facets.biUnion id).card = 27 ∧
      (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 →
        ∀ s ∈ facets, s.image (fun x i ↦ x (g.symm i)) ∈ facets) ∧
      (∀ s ∈ facets, ((mod2Boundary facets).filter fun F ↦ F ⊆ s).card ≤ 1) ∧
      (∀ s ∈ facets, ∀ F ∈ mod2Boundary facets, F ⊆ s →
        ∀ p ∈ s \ F, ∃ T₀ ∈ mod2Boundary facets, T₀ ≠ F ∧ p ∈ T₀) ∧
      ¬ IsShellable facets := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Purely combinatorial strong non-shellability criterion: any finite family of 4-element sets with
triangle degrees at most `2`, nonempty mod-2 boundary, at most one boundary triangle per facet, and
every opposite apex in another boundary triangle is not shellable.
-/
@[category research solved, AMS 52 57, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-19944/blob/9380feb7917997d65e9cd68d0d707320e259cc63/Mathoverflow19944.lean#L2222"]
theorem mathoverflow_19944.variants.not_isShellable_of_no_free_facet.{u}
    {α : Type u} [DecidableEq α]
    (facets : Finset (Finset α))
    (hcard4 : ∀ s ∈ facets, s.card = 4)
    (hdeg : ∀ F : Finset α, F.card = 3 → (facets.filter fun s ↦ F ⊆ s).card ≤ 2)
    (hbdry : (mod2Boundary facets).Nonempty)
    (hle1 : ∀ s ∈ facets, ((mod2Boundary facets).filter fun F ↦ F ⊆ s).card ≤ 1)
    (hapex : ∀ s ∈ facets, ∀ F ∈ mod2Boundary facets, F ⊆ s →
      ∀ p ∈ s \ F, ∃ T₀ ∈ mod2Boundary facets, T₀ ≠ F ∧ p ∈ T₀) :
    ¬ IsShellable facets := by
  sorry

end Mathoverflow19944

end
