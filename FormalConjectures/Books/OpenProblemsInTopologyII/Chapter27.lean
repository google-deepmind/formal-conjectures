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
# Small Dowker spaces

*Reference:* Paul J. Szeptycki, *Small Dowker spaces*, in E. Pearl (ed.),
*Open Problems in Topology II*, Elsevier, 2007, Chapter 27, pp. 233–240.

These are the questions in the book without extra set-theoretic assumptions,
except for Problem 499, which explicitly assumes the continuum hypothesis.
In particular, an example under CH alone would not settle Problem 490 in ZFC.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter27

open TopologicalSpace Set
open scoped Cardinal

/-- A normal Hausdorff space whose product with the closed unit interval is not normal. -/
def Dowker (X : Type) [TopologicalSpace X] : Prop :=
  T4Space X ∧ ¬ NormalSpace (X × unitInterval)

/-- Every point has a countable open neighborhood. -/
def LocallyCountable (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable

/-- Problem 487. Is there a Dowker space of cardinality $\aleph_1$? -/
@[category research open, question, AMS 3 54]
theorem problem_487 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧ #X = ℵ₁ := by
  sorry

/-- Problem 488. Is there a first countable Dowker space? -/
@[category research open, question, AMS 3 54]
theorem problem_488 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧ FirstCountableTopology X := by
  sorry

/-- Problem 489. Is there a separable Dowker space? -/
@[category research open, question, AMS 3 54]
theorem problem_489 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧ SeparableSpace X := by
  sorry

/-- Problem 490. Is there a locally compact Dowker space? -/
@[category research open, question, AMS 3 54]
theorem problem_490 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧ LocallyCompactSpace X := by
  sorry

/-- Problem 491. Is there a locally countable Dowker space? -/
@[category research open, question, AMS 3 54]
theorem problem_491 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧ LocallyCountable X := by
  sorry

/-- Problem 492. Is there a submetrizable Dowker space? A continuous injection
into a metric space gives a coarser metrizable topology by pullback. -/
@[category research open, question, AMS 3 54]
theorem problem_492 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (f : X → Y), Continuous f ∧ Function.Injective f := by
  sorry

/-- Problem 493. Is there a locally compact, locally countable, separable Dowker
space of cardinality $\aleph_1$? -/
@[category research open, question, AMS 3 54]
theorem problem_493 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧ #X = ℵ₁ ∧
      LocallyCompactSpace X ∧ LocallyCountable X ∧ SeparableSpace X := by
  sorry

/-- Problem 498. Is there a Dowker space of cardinality at most $\mathfrak p$?
We compare its size with that of every family with the strong finite intersection
property and no infinite pseudointersection. -/
@[category research open, question, AMS 3 54]
theorem problem_498 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧
      ∀ F : Set (Set ℕ), (∀ G ⊆ F, G.Finite → (⋂₀ G).Infinite) →
        (¬ ∃ A : Set ℕ, A.Infinite ∧ ∀ B ∈ F, (A \ B).Finite) → #X ≤ #F := by
  sorry

/-- Problem 499 (Balogh and Nyikos). Does CH imply that there is a locally
compact Dowker space? -/
@[category research open, question, AMS 3 54]
theorem problem_499 :
    (𝔠 : Cardinal.{0}) = ℵ₁ →
      ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧ LocallyCompactSpace X := by
  sorry

/-- Problem 500. Does some Dowker space have a $\sigma$-disjoint basis? -/
@[category research open, question, AMS 54]
theorem problem_500 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧
      ∃ B : ℕ → Set (Set X), IsTopologicalBasis (⋃ n, B n) ∧
        ∀ n, (B n).PairwiseDisjoint id := by
  sorry

/-- Problem 501 (Reed). Is every normal Hausdorff space covered by countably
many open metrizable subspaces metrizable? -/
@[category research open, question, AMS 54]
theorem problem_501 :
    ∀ (X : Type) (_ : TopologicalSpace X), T4Space X →
      (∃ U : ℕ → Set X, (⋃ n, U n) = univ ∧ ∀ n, IsOpen (U n) ∧ MetrizableSpace (U n)) →
      MetrizableSpace X := by
  sorry

/-- Problem 502 (Tall and Watson). Does some Dowker space have a locally countable
open refinement of every open cover? -/
@[category research open, question, AMS 54]
theorem problem_502 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧
      ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
        ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = univ ∧
          ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Countable := by
  sorry

/-- Problem 505 (Davis). Does some Dowker space admit a symmetric distance determining
its open sets? No triangle inequality is required, and the balls need not be open. -/
@[category research open, question, AMS 54]
theorem problem_505 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dowker X ∧
      ∃ d : X → X → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ y, d x y < ε → y ∈ U := by
  sorry

end OpenProblemsInTopologyII.Chapter27
