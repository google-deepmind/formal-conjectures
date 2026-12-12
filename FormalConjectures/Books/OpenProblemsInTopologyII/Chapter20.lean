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
# Good, splendid and Jakovlev spaces

*References:*
- I. Juhász and W. A. R. Weiss, *Good, splendid and Jakovlev*, in E. Pearl (ed.),
  *Open Problems in Topology II*, Elsevier, 2007, Chapter 20, pp. 185–188.
- S. Clontz and A. Dow, [Almost compatible functions and infinite length games](
  https://webpages.charlotte.edu/adow/InfiniteGames.pdf), Lemma 13 and Question 15.

The question numbers refer to the margins. We use the chapter's definition of a
Jakovlev space. Questions about examples in ZFC are stated without extra hypotheses.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter20

open Set
open scoped Cardinal Ordinal

/-- A good space is regular Hausdorff, countably compact and locally countable. -/
def Good (X : Type) [TopologicalSpace X] : Prop :=
  T3Space X ∧ CountablyCompactSpace X ∧
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable

/-- A good space is splendid if closures of countable sets are countable. -/
def Splendid (X : Type) [TopologicalSpace X] : Prop :=
  Good X ∧ ∀ s : Set X, s.Countable → (closure s).Countable

/-- Problem 415 (van Douwen). Is there a good space of size continuum? -/
@[category research open, question, AMS 3 54]
theorem problem_415 :
    ∃ (X : Type) (_ : TopologicalSpace X), Good X ∧ #X = 𝔠 := by
  sorry

/-- Problem 416 (van Douwen). Do good spaces have arbitrarily large cardinality? -/
@[category research open, question, AMS 3 54]
theorem problem_416 :
    ∀ κ : Cardinal.{0}, ∃ (X : Type) (_ : TopologicalSpace X), Good X ∧ κ ≤ #X := by
  sorry

/-- Problem 417. Is there a good space of size $\operatorname{cf}([\aleph_\omega]^\omega,
\subseteq)$? We express cofinality as the least size of a cofinal family of
countably infinite subsets of a set of size $\aleph_\omega$. -/
@[category research open, question, AMS 3 54]
theorem problem_417 :
    ∃ (X : Type) (_ : TopologicalSpace X) (Y : Type), Good X ∧ #Y = ℵ_ ω ∧
      IsLeast {κ | ∃ F : Set (Set Y), #F = κ ∧ (∀ s ∈ F, #s = ℵ₀) ∧
        ∀ a : Set Y, #a = ℵ₀ → ∃ s ∈ F, a ⊆ s} (#X) := by
  sorry

/-- Problem 418. Is there a good space that is not splendid? -/
@[category research open, question, AMS 3 54]
theorem problem_418 :
    ∃ (X : Type) (_ : TopologicalSpace X), Good X ∧ ¬ Splendid X := by
  sorry

/-- Problem 419. Is the existence of a splendid space of cardinality $\kappa$
equivalent to that of a cofinal Kurepa family on a set of size $\kappa$?
Here the family may have finite members, as in Chapter 20. The cardinality
constraint concerns the underlying set. -/
@[category research open, question, AMS 3 54]
theorem problem_419 :
    ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ →
      ((∃ (X : Type) (_ : TopologicalSpace X), Splendid X ∧ #X = κ) ↔
        ∃ (Y : Type) (F : Set (Set Y)), #Y = κ ∧ (∀ s ∈ F, s.Countable) ∧
          ∀ a : Set Y, a.Countable →
            (∃ s ∈ F, a ⊆ s) ∧ ((fun s ↦ a ∩ s) '' F).Countable) := by
  sorry

/-- Each point has a unique level. Its countable open neighborhood can meet only
lower levels away from the point. Every infinite subset of a level has an
accumulation point in the whole space. -/
def Jakovlev (X : Type) [TopologicalSpace X] : Prop :=
  ℵ₀ < #X ∧ T3Space X ∧ ∃ level : X → ℕ,
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable ∧
      ∀ y ∈ U, y ≠ x → level y < level x) ∧
    ∀ n : ℕ, ∀ A : Set X, A ⊆ level ⁻¹' {n} → A.Infinite → (derivedSet A).Nonempty

/-- The cardinality predicate $J(\kappa)$ of the chapter. -/
def J (κ : Cardinal.{0}) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), Jakovlev X ∧ #X = κ

/-- Problem 420. Does a Jakovlev space exist? -/
@[category research open, question, AMS 3 54]
theorem problem_420 : ∃ κ, J κ := by
  sorry

/-- Problem 421. Is there a Jakovlev space of size continuum? -/
@[category research open, question, AMS 3 54]
theorem problem_421 : J 𝔠 := by
  sorry

/-- Problem 421, successor case. Is there a Jakovlev space of size $\mathfrak c^+$? -/
@[category research open, question, AMS 3 54]
theorem problem_421_succ : J (Order.succ 𝔠) := by
  sorry

/-- Problem 422. Does $J(\mathfrak c)$ imply $J(\mathfrak c^+)$? -/
@[category research open, question, AMS 3 54]
theorem problem_422 : J 𝔠 → J (Order.succ 𝔠) := by
  sorry

/-- Problem 423. Do Jakovlev spaces have arbitrarily large cardinality? -/
@[category research open, question, AMS 3 54]
theorem problem_423 : ∀ κ : Cardinal.{0}, ∃ μ : Cardinal.{0}, κ ≤ μ ∧ J μ := by
  sorry

end OpenProblemsInTopologyII.Chapter20
