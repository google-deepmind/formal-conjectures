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
# Questions in and out of context

D. P. Bellamy, Chapter 30 in E. Pearl (ed.), *Open Problems in Topology II*,
Elsevier, 2007, pp. 259–262. Numbers refer to the margins of the book.

We work with metric continua unless a question explicitly allows more general
spaces. We allow singleton subcontinua, in particular in Conjecture 1.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter30

open ContinuumTheory Topology TopologicalSpace Set

attribute [local instance] TopologicalSpace.vietoris

/-- Problem 520 (Conjecture 1). Some indecomposable subcontinuum meets its
image. This follows from R. Mańka, *Results and problems in fixed point theory
for tree-like continua*, Topology Proc. 39 (2012), Theorem 1.4. A fixed point
gives a singleton witness. -/
@[category research solved, AMS 54]
theorem problem_520 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → TreeLike X →
      ∀ f : X → X, Continuous f → ∃ W : Set X,
        IsSubcontinuum W ∧ Indecomposable W ∧ (f '' W ∩ W).Nonempty := by
  sorry

/-- Problem 521 (Passmore, Conjecture 2). A pseudo-arc in $C(P)$ need not lie
in any Whitney level. See A. Illanes and E. R. Márquez, *Pseudo-arcs in the
hyperspace of subcontinua of the pseudo-arc*, Topology Appl. (2024), 108726. -/
@[category research solved, AMS 54]
theorem problem_521 :
    ¬ ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P →
      ∀ Q : Set (Continua P), IsPseudoArc Q →
        ∃ (μ : Continua P → ℝ) (t : ℝ), IsWhitney μ ∧ ∀ A ∈ Q, μ A = t := by
  sorry

/-- Problem 522 (Cook, Conjecture 3). A compact set whose nondegenerate
components are pseudo-arcs lies in a pseudo-arc in the same ambient space.
The intended range starts in the plane. See A. Illanes, *Closed subsets of
Euclidean spaces contained in pseudo-arcs*, Topology Proc. 47 (2016), 15–37. -/
@[category research solved, AMS 54]
theorem problem_522 :
    ∀ n : ℕ, 2 ≤ n → ∀ A : Set (Fin n → ℝ), IsCompact A →
      (∀ x ∈ A, (connectedComponentIn A x).Subsingleton ∨ IsPseudoArc (connectedComponentIn A x)) →
      ∃ P : Set (Fin n → ℝ), A ⊆ P ∧ IsPseudoArc P := by
  sorry

/-- Problem 523 (Conjecture 4). Embed the original Euclidean space as the
hyperplane with first coordinate zero. -/
@[category research open, AMS 54]
theorem problem_523 :
    ∀ n : ℕ, ∀ A : Set (Fin n → ℝ), IsCompact A →
      (∀ x ∈ A, HereditarilyIndecomposable (connectedComponentIn A x)) →
      ∃ M : Set (ℝ × (Fin n → ℝ)), (fun x ↦ (0, x)) '' A ⊆ M ∧
        IsSubcontinuum M ∧ HereditarilyIndecomposable M := by
  sorry

/-- All pseudo-arcs are homeomorphic, so one space suffices for all factors. -/
def EmbedsInPower (X : Type) [TopologicalSpace X] (k : ℕ) : Prop :=
  ∃ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P ∧ ∃ f : X → (Fin k → P), IsEmbedding f

/-- Problem 524 (Conjecture 5). A finite-dimensional hereditarily indecomposable
continuum embeds in a finite product of pseudo-arcs. -/
@[category research open, AMS 54]
theorem problem_524 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → HereditarilyIndecomposable X →
      (∃ n, HasLebesgueCoveringDimensionLE X n) → ∃ k, EmbedsInPower X k := by
  sorry

/-- Problem 525 (Conjecture 6). In dimension $n$, $2n+1$ factors suffice. -/
@[category research open, AMS 54]
theorem problem_525 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → HereditarilyIndecomposable X →
      ∀ n, HasLebesgueCoveringDimensionEq X n → EmbedsInPower X (2 * n + 1) := by
  sorry

/-- Problem 526 (Conjecture 7). Two factors suffice for planar continua. -/
@[category research open, AMS 54]
theorem problem_526 :
    ∀ X : Set (ℝ × ℝ), IsSubcontinuum X → HereditarilyIndecomposable X → EmbedsInPower X 2 := by
  sorry

/-- Problem 527 (Conjecture 8). The diagonal of the square of a chainable
continuum has a basis of connected open neighborhoods. -/
@[category research open, AMS 54]
theorem problem_527 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Chainable X →
      ∀ U : Set (X × X), IsOpen U → diagonal X ⊆ U →
        ∃ V : Set (X × X), IsOpen V ∧ IsConnected V ∧ diagonal X ⊆ V ∧ V ⊆ U := by
  sorry

/-- The remainder of the Stone–Čech compactification. -/
abbrev Remainder (X : Type) [TopologicalSpace X] :=
  {p : StoneCech X // p ∉ range (stoneCechUnit : X → StoneCech X)}

/-- The orbit under all self-homeomorphisms of the ambient space. -/
def orbitOf {X : Type} [TopologicalSpace X] (x : X) : Set X :=
  {y | ∃ h : X ≃ₜ X, h x = y}

/-- Problem 528 (Problem 9). Is each orbit in the remainder of the half-line connected? -/
@[category research open, question, AMS 54]
theorem problem_528 :
    ∀ p : Remainder (Ici (0 : ℝ)), IsConnected (orbitOf p) := by
  sorry

/-- Problem 529 (Nadler, Problem 10). Is every nondegenerate invertible
chainable continuum a pseudo-arc? -/
@[category research open, question, AMS 54]
theorem problem_529 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → Chainable X →
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ h : X ≃ₜ X, h '' Uᶜ ⊆ U) → IsPseudoArc X := by
  sorry

/-- Problem 530 (Problem 11). Do homogeneous tree-like continua have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_530 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → HomogeneousSpace X →
      TreeLike X → HasFPP X := by
  sorry

/-- An arc from the complement reaches the point at its last parameter. -/
def Accessible {M : Set (ℝ × ℝ)} (x : M) : Prop :=
  ∃ f : unitInterval → ℝ × ℝ, IsEmbedding f ∧ f 1 = x.val ∧ ∀ t, t ≠ 1 → f t ∉ M

/-- Problem 531 (Problem 12). Can the accessible points of a plane dendroid be
exactly its endpoints, with the endpoints totally disconnected? -/
@[category research open, question, AMS 54]
theorem problem_531 :
    ∃ M : Set (ℝ × ℝ), Dendroid M ∧ Nontrivial M ∧
      (∀ x : M, Accessible x ↔ x ∈ endpoints M) ∧ TotallyDisconnectedSpace (endpoints M) := by
  sorry

/-- Every nondegenerate connected subset of a widely connected space is dense. -/
def WidelyConnected (X : Type) [TopologicalSpace X] : Prop :=
  ConnectedSpace X ∧ Nontrivial X ∧ ∀ A : Set X, IsConnected A → A.Nontrivial → Dense A

/-- Problem 532 (Conjecture 13). Every widely connected separable metric space
admits a metrizable indecomposable compactification. -/
@[category research open, AMS 54]
theorem problem_532 :
    ∀ (W : Type) (_ : MetricSpace W), SeparableSpace W → WidelyConnected W →
      ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧ Indecomposable X ∧
        ∃ f : W → X, IsEmbedding f ∧ DenseRange f := by
  sorry

/-- Problem 533 (Problem 14). Is the Stone–Čech compactification of every
widely connected Tychonoff space indecomposable? -/
@[category research open, question, AMS 54]
theorem problem_533 :
    ∀ (W : Type) (_ : TopologicalSpace W), T35Space W → WidelyConnected W →
      Indecomposable (StoneCech W) := by
  sorry

/-- Problem 534 (Problem 15). Widely connected spaces exist in arbitrarily large
cardinalities. See D. S. Lipham, *Compactifications of indecomposable topological
spaces*, Auburn University, 2017, Theorem 2.25. -/
@[category research solved, question, AMS 54]
theorem problem_534 :
    ∀ κ : Cardinal.{0}, ∃ (W : Type) (_ : TopologicalSpace W),
      T35Space W ∧ WidelyConnected W ∧ κ ≤ Cardinal.mk W := by
  sorry

/-- A quotient presentation of $X$ as a suspension over $Y$ with poles $p,q$.
The continuous surjection is a quotient map for compact $Y$ and Hausdorff $X$. -/
def SuspendsTo (Y X : Type) [TopologicalSpace Y] [TopologicalSpace X] (p q : X) : Prop :=
  ∃ f : Y × unitInterval → X, Continuous f ∧ Function.Surjective f ∧
    (∀ y, f (y, 0) = p ∧ f (y, 1) = q) ∧
    ∀ a b, f a = f b ↔ a = b ∨ (a.2 = 0 ∧ b.2 = 0) ∨ (a.2 = 1 ∧ b.2 = 1)

/-- Every pair of distinct points can serve as poles. The base is homeomorphic
to the closed equatorial slice, hence compact and metrizable. -/
def AbsoluteSuspension (X : Type) [TopologicalSpace X] : Prop :=
  NondegenerateContinuum X ∧ ∀ p q : X, p ≠ q →
    ∃ (Y : Type) (_ : TopologicalSpace Y), CompactSpace Y ∧ MetrizableSpace Y ∧ SuspendsTo Y X p q

/-- Problem 535 (de Groot, Conjecture 16). A finite-dimensional absolute
suspension is a sphere. We use the standard Euclidean coordinate model. -/
@[category research open, AMS 54]
theorem problem_535 :
    ∀ (X : Type) (_ : TopologicalSpace X), AbsoluteSuspension X →
      ∀ n, HasLebesgueCoveringDimensionEq X n →
        Nonempty (X ≃ₜ {x : Fin (n + 1) → ℝ // ∑ i, x i ^ 2 = 1}) := by
  sorry

/-- Problem 536 (Lysko, Conjecture 17). Suspending an absolute suspension
again gives an absolute suspension. -/
@[category research open, AMS 54]
theorem problem_536 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      AbsoluteSuspension X → MetricContinuum Y →
        ∀ p q : Y, p ≠ q → SuspendsTo X Y p q → AbsoluteSuspension Y := by
  sorry

/-- Problem 537 (Wilson, Problem 18). Can a nondegenerate homogeneous compact
Hausdorff continuum be uniquely arcwise connected? -/
@[category research open, question, AMS 54]
theorem problem_537 :
    ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧ ConnectedSpace X ∧
      Nontrivial X ∧ HomogeneousSpace X ∧ UniquelyArcwiseConnected X := by
  sorry

/-- The hypotheses on the ambient continuum in Problems 538–540. -/
def HomogeneousArcwise (X : Type) [TopologicalSpace X] : Prop :=
  NondegenerateContinuum X ∧ HomogeneousSpace X ∧ ArcwiseConnected X ∧ ¬ IsSimpleClosedCurve X

/-- Problem 538 (Lum, Problem 19). Must the space contain arbitrarily small circles? -/
@[category research open, question, AMS 54]
theorem problem_538 :
    ∀ (X : Type) (_ : MetricSpace X), HomogeneousArcwise X →
      ∀ ε : ℝ, 0 < ε → ∃ C : Set X, IsSimpleClosedCurve C ∧ Metric.diam C < ε := by
  sorry

/-- Each pair of distinct points lies on a common simple closed curve. -/
def CyclicallyConnected (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ C : Set X, IsSimpleClosedCurve C ∧ x ∈ C ∧ y ∈ C

/-- Problem 539 (Conjecture 20). Every arc component of an open set is cyclically
connected. Arc components are maximal arcwise connected subsets. -/
@[category research open, AMS 54]
theorem problem_539 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousArcwise X →
      ∀ U : Set X, IsOpen U → ∀ M : Set X, M.Nonempty → M ⊆ U → ArcwiseConnected M →
        (∀ N : Set X, M ⊆ N → N ⊆ U → ArcwiseConnected N → N = M) → CyclicallyConnected M := by
  sorry

/-- Problem 540 (Problem 21). Is every arcwise connected open subset cyclically connected? -/
@[category research open, question, AMS 54]
theorem problem_540 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousArcwise X →
      ∀ U : Set X, IsOpen U → ArcwiseConnected U → CyclicallyConnected U := by
  sorry

/-- Jones's set function. A point survives if every continuum neighborhood meets $A$. -/
def jones {X : Type} [TopologicalSpace X] (A : Set X) : Set X :=
  {x | ∀ W : Set X, IsSubcontinuum W → x ∈ interior W → (W ∩ A).Nonempty}

/-- Continuity on the hyperspace of all nonempty closed sets, with the Vietoris topology. -/
def ContinuousJones (X : Type) [TopologicalSpace X] : Prop :=
  Continuous (fun A : Hyperspace X ↦ jones A.val)

/-- Problem 541 (Conjecture 22). Continuity of Jones's function on $C(X)$
implies continuity on $2^X$. -/
@[category research open, AMS 54]
theorem problem_541 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      Continuous (fun A : Continua X ↦ jones A.val) → ContinuousJones X := by
  sorry

/-- Problem 542 (Nadler and Bellamy, Conjecture 23). Jones's function can fail
to be continuous on a one-dimensional homogeneous continuum. See S. Macías,
*Homogeneous continua for which the set function T is continuous*,
Topology Appl. 153 (2006), 3397–3401, doi:10.1016/j.topol.2006.02.003. -/
@[category research solved, AMS 54]
theorem problem_542 :
    ¬ ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → HomogeneousSpace X →
      HasLebesgueCoveringDimensionEq X 1 → ContinuousJones X := by
  sorry

/-- The tendril class of $x$, also called its meager composant. Compact subsets
of a metric space are closed, so empty interior suffices for nowhere density. -/
def tendril {X : Type} [TopologicalSpace X] (x : X) : Set X :=
  {y | ∃ W : Set X, IsSubcontinuum W ∧ interior W = ∅ ∧ x ∈ W ∧ y ∈ W}

/-- Problem 543 (Problem 24). Can a proper tendril class be both open and dense? -/
@[category research open, question, AMS 54]
theorem problem_543 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧
      ∃ x : X, tendril x ≠ univ ∧ IsOpen (tendril x) ∧ Dense (tendril x) := by
  sorry

/-- Problem 544 (Problem 25). If there are at least two tendril classes and
all of them are dense, must the continuum be indecomposable? -/
@[category research open, question, AMS 54]
theorem problem_544 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      (∀ x : X, Dense (tendril x)) → (∃ x y : X, tendril x ≠ tendril y) → Indecomposable X := by
  sorry

/-- Homeomorphic subspaces are equivalent under an ambient homeomorphism.
The homeomorphism between the subspaces need not itself extend. -/
def Thin (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, Nonempty (A ≃ₜ B) → ∃ h : X ≃ₜ X, h '' A = B

/-- Problem 545 (Doyle, Problem 26). Is there an infinite thin space? -/
@[category research open, question, AMS 54]
theorem problem_545 :
    ∃ (X : Type) (_ : TopologicalSpace X), Infinite X ∧ Thin X := by
  sorry

/-- Problem 545, specific version. Can one obtain such a space as an orbit of
a remainder point under the homeomorphisms of the compactification or its remainder? -/
@[category research open, question, AMS 54]
theorem problem_545_orbit :
    ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧ ∃ p : Remainder X,
      (Infinite (orbitOf p.val) ∧ Thin (orbitOf p.val)) ∨
      (Infinite (orbitOf p) ∧ Thin (orbitOf p)) := by
  sorry

end OpenProblemsInTopologyII.Chapter30
