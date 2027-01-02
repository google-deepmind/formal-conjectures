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
# Centralizers in virtually compact special groups

Kourovka Notebook Problem 20.61 asks whether the centralizer of any element of a virtually
compact special group is itself virtually compact special.

A compact cube complex is special in the sense of Haglund--Wise when it is nonpositively
curved, each hyperplane is embedded and two-sided, no hyperplane directly self-osculates,
and no two hyperplanes inter-osculate. A group is compact special when it is the fundamental
group of a compact connected special cube complex, and virtually compact special when it has
a finite-index subgroup that is compact special. The centralizer of an element $g$ is the
subgroup of elements that commute with $g$.

The December 2026 Kourovka Notebook lists Problem 20.61 with no solution comment. If the
ambient group is hyperbolic, Haglund and Wise proved that centralizers are quasiconvex and
hence virtually compact special. The question for a general virtually compact special group,
including the non-hyperbolic case, remains open.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.61.
- [HW08] F. Haglund and D. T. Wise, *Special cube complexes*, Geom. Funct. Anal. **17**
  (2008), 1551--1620.
- [MZ16] A. Minasyan and P. Zalesskii, *Virtually compact special hyperbolic groups are
  conjugacy separable*, Comment. Math. Helv. **91** (2016), 609--627. arXiv:1504.00613.
-/

@[expose] public section

namespace Kourovka.«20.61»


/-- Every element belongs to its own centralizer. -/
@[category test, AMS 20]
theorem mem_centralizer_self {G : Type} [Group G] (g : G) :
    g ∈ Subgroup.centralizer ({g} : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  simp only [Set.mem_singleton_iff] at hh
  subst hh
  rfl

/-- The centralizer of the identity is the whole group. -/
@[category test, AMS 20]
theorem centralizer_one_eq_top (G : Type) [Group G] :
    Subgroup.centralizer ({1} : Set G) = ⊤ := by
  rw [Subgroup.centralizer_eq_top_iff_subset]
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  subst hx
  exact Subgroup.one_mem _

/-- The whole group has finite index. -/
@[category test, AMS 20]
theorem top_finiteIndex (G : Type) [Group G] : (⊤ : Subgroup G).FiniteIndex :=
  inferInstance

/-- Opposite edges of a square determine the same hyperplane. -/
@[category test, AMS 20]
theorem hyperplaneRel_of_opposite (X : FiniteCubeComplex) {e e' : X.Cube 1}
    (h : X.Opposite e e') : X.hyperplaneRel e e' :=
  Relation.EqvGen.rel _ _ h

/-- The identity belongs to the centralizer of every element. -/
@[category test, AMS 20]
theorem one_mem_centralizer {G : Type} [Group G] (g : G) :
    (1 : G) ∈ Subgroup.centralizer ({g} : Set G) :=
  Subgroup.one_mem _

/--
If $G$ is virtually compact special, is the centralizer of every element of $G$ itself
virtually compact special?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_61 :
    ∀ (G : Type) [Group G],
      IsVirtuallyCompactSpecial G →
        ∀ g : G, IsVirtuallyCompactSpecial (Subgroup.centralizer ({g} : Set G)) := by
  sorry

end Kourovka.«20.61»
