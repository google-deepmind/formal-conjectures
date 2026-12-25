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
# Problem 21.136

by John S. Wilson

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.136.

A profinite group is a compact, Hausdorff, totally disconnected topological group. The
statement is known when $G$ is (topologically) finitely generated
(J. S. Wilson, Arch. Math., 120 (2023), 557--563).
-/

@[expose] public section

namespace Kourovka.«21.136»

/-- The conjugacy classes of $G$ consisting of elements of infinite order. -/
def infiniteOrderConjClasses (G : Type*) [Group G] : Set (ConjClasses G) :=
  {c | ∃ g : G, ConjClasses.mk g = c ∧ ¬ IsOfFinOrder g}

/--
Let $G$ be a profinite group with fewer than $2^{\aleph_0}$ conjugacy classes of elements of
infinite order. Must $G$ be a torsion group?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_21_136 :
    ∀ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      Cardinal.mk (infiniteOrderConjClasses G) < Cardinal.continuum →
        ∀ g : G, IsOfFinOrder g := by
  sorry

/-- Every element of a finite group has finite order. -/
@[category test, AMS 20]
theorem isOfFinOrder_of_finite {G : Type*} [Group G] [Finite G] (g : G) :
    IsOfFinOrder g :=
  _root_.isOfFinOrder_of_finite g

/-- A finite group has no conjugacy classes of elements of infinite order. -/
@[category test, AMS 20]
theorem infiniteOrderConjClasses_eq_empty_of_finite {G : Type*} [Group G] [Finite G] :
    infiniteOrderConjClasses G = ∅ := by
  ext c
  simp only [infiniteOrderConjClasses, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨g, _, hg⟩
  exact hg (_root_.isOfFinOrder_of_finite g)

/-- The trivial group is a torsion group. -/
@[category test, AMS 20]
theorem punit_torsion (g : PUnit) : IsOfFinOrder g :=
  _root_.isOfFinOrder_of_finite g

end Kourovka.«21.136»
