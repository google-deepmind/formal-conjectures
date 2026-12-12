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
# Linearly Lindelöf problems

*Reference:* Elliott Pearl, *Linearly Lindelöf problems*, in E. Pearl (ed.),
*Open Problems in Topology II*, Elsevier, 2007, Chapter 26, pp. 225–231.

Regular and normal spaces here are $T_1$, and locally compact spaces are Hausdorff.
We take the spaces in Pavlov's Questions 11–13 to be Tychonoff, the factors in
Question 17 to be regular as in Moore's Michael space construction, and the space in
Question 18 to be Hausdorff. Pearl does not specify separation axioms in these questions.
Questions asking for a ZFC result are stated without additional set-theoretic hypotheses.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter26

open TopologicalSpace Topology Set
open scoped Cardinal Ordinal

/-- Every increasing open cover indexed by a cardinal has a countable subcover. -/
def LinearlyLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (κ : Cardinal.{0}) (U : κ.ord.ToType → Set X), Monotone U → (∀ i, IsOpen (U i)) →
    (⋃ i, U i) = univ → ∃ s : Set κ.ord.ToType, s.Countable ∧ (⋃ i ∈ s, U i) = univ

/-- Question 1 (464). Is every normal linearly Lindelöf space Lindelöf? -/
@[category research open, question, AMS 54]
theorem problem_464 :
    ∀ (X : Type) (_ : TopologicalSpace X), T4Space X → LinearlyLindelof X → LindelofSpace X := by
  sorry

/-- The least cardinality of a topological basis, with the usual lower bound $\aleph_0$. -/
noncomputable def weight (X : Type) [TopologicalSpace X] : Cardinal.{0} :=
  (⨅ B : {B : Set (Set X) // IsTopologicalBasis B}, #B.1) + ℵ₀

/--
A set $B$ converges to $x$ if every open neighbourhood of $x$ omits strictly fewer
than $|B|$ points of $B$.
-/
def ConvergesTo {X : Type} [TopologicalSpace X] (B : Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → #(B \ U : Set X) < #B

/--
Each subset of uncountable regular cardinality at most the weight of the space has a
subset of the same cardinality converging to a point of the space.
-/
def SequentiallyLinearlyLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ℵ₀ < #A → Cardinal.IsRegular (#A) → #A ≤ weight X →
    ∃ B ⊆ A, #B = #A ∧ ∃ x : X, ConvergesTo B x

/--
Question 2 (465, Kojman and Lubitch). Is there a sequentially linearly Lindelöf
Hausdorff space which is not Lindelöf?
-/
@[category research open, question, AMS 3 54]
theorem problem_465 :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ SequentiallyLinearlyLindelof X ∧
      ¬ LindelofSpace X := by
  sorry

/-- Every discrete subspace has Lindelöf closure in the ambient space. -/
def DiscretelyLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, DiscreteTopology D → IsLindelof (closure D)

/-- Question 3 (466). Is every regular discretely Lindelöf space Lindelöf? -/
@[category research open, question, AMS 54]
theorem problem_466 :
    ∀ (X : Type) (_ : TopologicalSpace X), T3Space X → DiscretelyLindelof X → LindelofSpace X := by
  sorry

/-- Question 3 (467). Is every Tychonoff discretely Lindelöf space Lindelöf? -/
@[category research open, question, AMS 54]
theorem problem_467 :
    ∀ (X : Type) (_ : TopologicalSpace X), T35Space X → DiscretelyLindelof X → LindelofSpace X := by
  sorry

/-- Question 3 (468). Is every normal discretely Lindelöf space Lindelöf? -/
@[category research open, question, AMS 54]
theorem problem_468 :
    ∀ (X : Type) (_ : TopologicalSpace X), T4Space X → DiscretelyLindelof X → LindelofSpace X := by
  sorry

/-- Question 4 (469). Is every locally compact discretely Lindelöf space Lindelöf? -/
@[category research open, question, AMS 54]
theorem problem_469 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → LocallyCompactSpace X →
      DiscretelyLindelof X → LindelofSpace X := by
  sorry

/-- Every open cover of cardinality $\aleph_1$ has a countable subcover. -/
def OmegaOneLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), #U = ℵ₁ → (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ V ⊆ U, V.Countable ∧ ⋃₀ V = univ

/--
Question 5 (470). Does every first countable $\omega_1$-Lindelöf Hausdorff space
have cardinality at most the continuum?
-/
@[category research open, question, AMS 3 54]
theorem problem_470 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → FirstCountableTopology X →
      OmegaOneLindelof X → #X ≤ 𝔠 := by
  sorry

/--
Question 6 (471). Does every separable $\omega_1$-Lindelöf Hausdorff space of countable
tightness and countable pseudocharacter have cardinality at most the continuum?
Countable pseudocharacter means that each singleton is a $G_\delta$ set.
-/
@[category research open, question, AMS 3 54]
theorem problem_471 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → SeparableSpace X → OmegaOneLindelof X →
      (∀ (A : Set X) (x : X), x ∈ closure A → ∃ B ⊆ A, B.Countable ∧ x ∈ closure B) →
      HasGδSingletons X → #X ≤ 𝔠 := by
  sorry

/--
The Hušek number is at most $\aleph_1$ if no subset of uncountable regular cardinality
converges to a point outside it.
-/
def HusekLEAlephOne (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (A : Set X), x ∉ A → ℵ₁ ≤ #A → Cardinal.IsRegular (#A) → ¬ ConvergesTo A x

/--
Question 7 (472). Does every compact Hausdorff space of Hušek number at most
$\aleph_1$ have cardinality at most the continuum?
-/
@[category research open, question, AMS 3 54]
theorem problem_472 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      HusekLEAlephOne X → #X ≤ 𝔠 := by
  sorry

/--
Question 8 (473). Is every compact Hausdorff space of Hušek number at most $\aleph_1$
sequential?
-/
@[category research open, question, AMS 3 54]
theorem problem_473 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      HusekLEAlephOne X → SequentialSpace X := by
  sorry

/--
Question 9 (474). Is a compact Hausdorff space metrizable if the complement of its
diagonal in its square is linearly Lindelöf?
-/
@[category research open, question, AMS 54]
theorem problem_474 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      LinearlyLindelof {p : X × X // p.1 ≠ p.2} → MetrizableSpace X := by
  sorry

/-- A realcompact space embeds as a closed subspace of a product of real lines. -/
def Realcompact (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (ι : Type) (f : X → ι → ℝ), IsClosedEmbedding f

/-- Question 10 (475). Is there a realcompact linearly Lindelöf space that is not Lindelöf? -/
@[category research open, question, AMS 3 54]
theorem problem_475 :
    ∃ (X : Type) (_ : TopologicalSpace X), Realcompact X ∧ LinearlyLindelof X ∧
      ¬ LindelofSpace X := by
  sorry

/--
Question 11 (476, Pavlov). Does $\aleph_\omega < \mathfrak c$ suffice for a first
countable linearly Lindelöf Tychonoff space that is not Lindelöf?
-/
@[category research open, question, AMS 3 54]
theorem problem_476 :
    ((ℵ_ ω : Cardinal.{0}) < 𝔠) →
      ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ FirstCountableTopology X ∧
        LinearlyLindelof X ∧ ¬ LindelofSpace X := by
  sorry

/--
Question 11 (477, Pavlov). Does $2^{\aleph_\omega} = \mathfrak c$ suffice for a first
countable linearly Lindelöf Tychonoff space that is not Lindelöf?
-/
@[category research open, question, AMS 3 54]
theorem problem_477 :
    ((2 : Cardinal.{0}) ^ (ℵ_ ω) = 𝔠) →
      ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ FirstCountableTopology X ∧
        LinearlyLindelof X ∧ ¬ LindelofSpace X := by
  sorry

/--
Question 12 (478, Pavlov). Does $\aleph_\omega < \mathfrak c$ suffice for a linearly
Lindelöf Tychonoff space of countable pseudocharacter which is not Lindelöf?
-/
@[category research open, question, AMS 3 54]
theorem problem_478 :
    ((ℵ_ ω : Cardinal.{0}) < 𝔠) →
      ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ HasGδSingletons X ∧
        LinearlyLindelof X ∧ ¬ LindelofSpace X := by
  sorry

/--
Question 13 (479, Pavlov). Is there a pseudocompact first countable linearly Lindelöf
Tychonoff space that is not Lindelöf? Pseudocompactness means every continuous real-valued
function is bounded.
-/
@[category research open, question, AMS 54]
theorem problem_479 :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ FirstCountableTopology X ∧
      LinearlyLindelof X ∧ ¬ LindelofSpace X ∧
      ∀ f : X → ℝ, Continuous f → ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  sorry

/--
Question 14 (480). Is every locally compact first countable linearly Lindelöf
Hausdorff space Lindelöf?
-/
@[category research open, question, AMS 3 54]
theorem problem_480 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → LocallyCompactSpace X →
      FirstCountableTopology X → LinearlyLindelof X → LindelofSpace X := by
  sorry

/--
A basis has countable order if every strictly decreasing sequence of its members is
a neighbourhood basis at each point in the intersection.
-/
def HasBaseOfCountableOrder (X : Type) [TopologicalSpace X] : Prop :=
  ∃ B : Set (Set X), IsTopologicalBasis B ∧
    ∀ U : ℕ → Set X, (∀ n, U n ∈ B) → StrictAnti U →
      ∀ x : X, (∀ n, x ∈ U n) → ∀ V : Set X, IsOpen V → x ∈ V → ∃ n, U n ⊆ V

/--
Question 15 (481). Is there a nonmetrizable linearly Lindelöf space with a base of
countable order? The original paper of Arhangel'skiĭ and Buzyakova (reference [4]
of the chapter) assumes Tychonoff spaces.
-/
@[category research open, question, AMS 54]
theorem problem_481 :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ LinearlyLindelof X ∧
      HasBaseOfCountableOrder X ∧ ¬ MetrizableSpace X := by
  sorry

/--
Question 16 (482). Is every realcompact locally compact linearly Lindelöf space Lindelöf?
-/
@[category research open, question, AMS 54]
theorem problem_482 :
    ∀ (X : Type) (_ : TopologicalSpace X), Realcompact X → LocallyCompactSpace X →
      LinearlyLindelof X → LindelofSpace X := by
  sorry

/--
Question 17 (483, Moore). Are there two regular Lindelöf spaces whose product is
linearly Lindelöf but not Lindelöf?
-/
@[category research open, question, AMS 3 54]
theorem problem_483 :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      T3Space X ∧ T3Space Y ∧ LindelofSpace X ∧ LindelofSpace Y ∧
      LinearlyLindelof (X × Y) ∧ ¬ LindelofSpace (X × Y) := by
  sorry

/--
Question 18 (484, Moore). Is there a linearly Lindelöf Hausdorff space of cardinality
$\aleph_\omega$ which is not Lindelöf?
-/
@[category research open, question, AMS 3 54]
theorem problem_484 :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ #X = ℵ_ ω ∧
      LinearlyLindelof X ∧ ¬ LindelofSpace X := by
  sorry

/--
Question 19 (485, Moore). Is there a normal linearly Lindelöf space of weight
$\aleph_\omega$ which is not Lindelöf?
-/
@[category research open, question, AMS 3 54]
theorem problem_485 :
    ∃ (X : Type) (_ : TopologicalSpace X), T4Space X ∧ LinearlyLindelof X ∧
      ¬ LindelofSpace X ∧ weight X = ℵ_ ω := by
  sorry

/--
An Arhangel'skiĭ $p$-space admits a sequence of covers of $X$ by open subsets of
$\beta X$ such that the stars of any point of $X$ intersect only inside $X$.
See C. M. Pareek, *Characterizations of p-spaces*, Canad. Math. Bull. 14 (1971), Def. 2.1.
-/
def IsPSpace (X : Type) [TopologicalSpace X] : Prop :=
  T35Space X ∧ ∃ U : ℕ → Set (Set (StoneCech X)),
    (∀ n, (∀ u ∈ U n, IsOpen u) ∧ range (stoneCechUnit : X → StoneCech X) ⊆ ⋃₀ U n) ∧
    ∀ (x : X) (y : StoneCech X), (∀ n, ∃ u ∈ U n, stoneCechUnit x ∈ u ∧ y ∈ u) →
      y ∈ range (stoneCechUnit : X → StoneCech X)

/--
Question 20 (486). Is every product of two linearly Lindelöf $p$-spaces Lindelöf?
As printed, the answer is negative. Take the locally compact Hausdorff example of
Kunen (reference [15] of the chapter) and a singleton. A locally compact Hausdorff
space is open in its Stone–Čech compactification, so it is a $p$-space.

The *Spring Topology and Dynamics Conference 2004 Report*, Topology Proceedings 28,
Problem 9 of the general topology section, asks instead for a linearly Lindelöf product.
-/
@[category research solved, question, AMS 54]
theorem problem_486 :
    ¬ ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      IsPSpace X → IsPSpace Y → LinearlyLindelof X → LinearlyLindelof Y →
        LindelofSpace (X × Y) := by
  sorry

/--
Question 20 (486), countable version. Is every countable product of linearly Lindelöf
$p$-spaces Lindelöf? The same counterexample works by taking all other factors to be
singletons.
-/
@[category research solved, question, AMS 54]
theorem problem_486_countable :
    ¬ ∀ (X : ℕ → Type) (_ : ∀ i, TopologicalSpace (X i)),
      (∀ i, IsPSpace (X i)) → (∀ i, LinearlyLindelof (X i)) → LindelofSpace (∀ i, X i) := by
  sorry

end OpenProblemsInTopologyII.Chapter26
