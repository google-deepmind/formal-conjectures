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
# Gromov's surface subgroup conjecture

Gromov asked whether every one-ended word-hyperbolic group contains a closed hyperbolic surface
subgroup. Bestvina records the question as Q 1.6. A closed orientable surface of genus $g \ge 2$
has fundamental group
$$\pi_1(\Sigma_g) = \bigl\langle a_1,b_1,\dots,a_g,b_g \bigm| \prod_{i=1}^g [a_i,b_i] = 1\bigr\rangle.$$
Every closed non-orientable surface of negative Euler characteristic has an index-$2$ closed
orientable double cover of genus at least $2$. Thus it is equivalent to ask for a subgroup
isomorphic to the fundamental group of any closed hyperbolic surface.

Kahn and Markovic proved the three-manifold case in 2012: the fundamental group of a closed
hyperbolic $3$-manifold contains a surface subgroup. The conjecture remains open for arbitrary
one-ended hyperbolic groups.

Hyperbolicity is expressed via `Group.IsHyperbolic` (from the word metric) and one-endedness via
`Group.IsOneEnded` (from the Cayley graph).

*References:*
- [Gr87] M. Gromov, *Hyperbolic groups*, Essays in group theory, MSRI Publ. 8 (1987), 75–263.
- [Be04] M. Bestvina, *Questions in geometric group theory*, updated July 2004, Q 1.6,
  [pdf](https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf).
- [KM12] J. Kahn and V. Markovic, *Immersing almost geodesic surfaces in a closed hyperbolic
  three manifold*, Ann. of Math. 175 (2012), 1127–1190.
-/

@[expose] public section

namespace GromovSurfaceSubgroup

/-- The commutator $[a_i,b_i]$ in the free group on the standard generators of $\pi_1(\Sigma_g)$. -/
def surfaceCommutator (g : ℕ) (i : Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
    (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹

/-- The surface relator $\prod_{i=1}^g [a_i,b_i]$. -/
def surfaceRelator (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  ((List.finRange g).map (surfaceCommutator g)).prod

/-- The closed orientable surface group of genus $g$. -/
abbrev SurfaceGroup (g : ℕ) := PresentedGroup ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))

@[category test, AMS 20]
lemma surfaceRelator_eq_one (g : ℕ) :
    QuotientGroup.mk (s := Subgroup.normalClosure ({surfaceRelator g} : Set _))
      (surfaceRelator g) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure (by simp)

/-- **Gromov's surface subgroup conjecture.** Every one-ended Gromov-hyperbolic group contains a
subgroup isomorphic to $\pi_1(\Sigma_g)$ for some $g \ge 2$. -/
@[category research open, question, AMS 20]
theorem gromov_surface_subgroup_conjecture (G : Type) [Group G] [Group.IsHyperbolic G]
    (S : Set G) (hSfin : S.Finite) (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) (hone : Group.IsOneEnded G S) :
    ∃ (g : ℕ) (_hg : 2 ≤ g) (φ : SurfaceGroup g →* G), Function.Injective φ := by
  sorry

end GromovSurfaceSubgroup
