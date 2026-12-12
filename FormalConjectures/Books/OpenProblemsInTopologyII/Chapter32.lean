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
# Hyperspaces of continua

*Reference:* A. Illanes, *Hyperspaces of continua*, in E. Pearl (ed.),
*Open Problems in Topology II*, Elsevier, 2007, Chapter 32, pp. 279–288.

The chapter requires continua to have more than one point. The hyperspaces include
singletons. On nonempty closed subsets of compact metric spaces, the Vietoris topology
agrees with the topology induced by the Hausdorff metric.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter32

open TopologicalSpace Set Topology ContinuumTheory

attribute [local instance] TopologicalSpace.vietoris

/-- The symmetric product $F_n(X)$ of nonempty sets of at most $n$ points. -/
abbrev SymProduct (X : Type) (n : ℕ) :=
  {A : Set X // A.Nonempty ∧ A.encard ≤ n}

/-- The $n$-fold hyperspace $C_n(X)$ of sets with at most $n$ components. -/
abbrev Multi (X : Type) [TopologicalSpace X] (n : ℕ) :=
  {A : Set X // A.Nonempty ∧ IsClosed A ∧ Nonempty (ConnectedComponents A ↪ Fin n)}

/-- Homeomorphism of spaces. -/
def SameSpace (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  Nonempty (X ≃ₜ Y)

/-- Problem 585 (Problem 1). Must a continuum whose diameter is Whitney on $C(X)$ be an arc? -/
@[category research open, question, AMS 54]
theorem problem_585 :
    ∀ (X : Type) (_ : MetricSpace X), NondegenerateContinuum X →
      IsWhitney (fun A : Continua X ↦ Metric.diam A.val) → IsArc X := by
  sorry

/-- Some compatible metric makes diameter open into $[0,\operatorname{diam} X]$.
A homeomorphic metric copy lets us vary the metric without changing the topology. -/
def HasOpenDiameter (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y), SameSpace X Y ∧
    ∀ U : Set (Hyperspace Y), IsOpen U → ∃ V : Set ℝ, IsOpen V ∧
      (fun A : Hyperspace Y ↦ Metric.diam A.val) '' U = V ∩ Icc 0 (Metric.diam (univ : Set Y))

/-- Problem 587 (Problem 3). Does the suspension of every nonempty compact metric space
admit an open diameter mapping? The two end slices are collapsed separately.
Abobaker, Charatonik and Roe settled the sphere case (Topology Proc. 63 (2024), 103–106). -/
@[category research open, question, AMS 54]
theorem problem_587 :
    ∀ (X Y : Type) (_ : MetricSpace X) (_ : TopologicalSpace Y),
      Nonempty X → CompactSpace X → NondegenerateContinuum Y →
      ∀ q : X × unitInterval → Y, Continuous q → Function.Surjective q →
        (∀ a b, q a = q b ↔ a = b ∨ (a.2 = 0 ∧ b.2 = 0) ∨ (a.2 = 1 ∧ b.2 = 1)) →
        HasOpenDiameter Y := by
  sorry

/-- Problem 588 (Problem 4). Does every dendrite admit an open diameter mapping? -/
@[category research open, question, AMS 54]
theorem problem_588 :
    ∀ (X : Type) (_ : TopologicalSpace X), Nontrivial X → Dendrite X → HasOpenDiameter X := by
  sorry

/-- Problem 588 (Problem 4), the finite graph case. -/
@[category research open, question, AMS 54]
theorem problem_588_graph :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → IsFiniteGraph X →
      HasOpenDiameter X := by
  sorry

/-- Problem 588 (Problem 4), the locally connected continuum case. -/
@[category research open, question, AMS 54]
theorem problem_588_locallyConnected :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → LocallyConnectedSpace X →
      HasOpenDiameter X := by
  sorry

/-- $X$ is the cone over $Y$. A continuous surjection from the compact cylinder to
a Hausdorff space is a quotient map, so it suffices to specify its fibers. -/
def ConeOver (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ q : Y × unitInterval → X, Continuous q ∧ Function.Surjective q ∧
    ∀ a b, q a = q b ↔ a = b ∨ (a.2 = 0 ∧ b.2 = 0)

/-- A simple $m$-od for some $m ≥ 3$. -/
def IsSimpleOd (X : Type) [TopologicalSpace X] : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ ConeOver X (Fin m)

/-- A cone over a compact metric space, with no connectedness requirement on the base. -/
def IsCone (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y), CompactSpace Y ∧ Nonempty Y ∧ ConeOver X Y

/-- Finite covering dimension. -/
def FiniteDim (X : Type) [TopologicalSpace X] : Prop :=
  ∃ n : ℕ, HasLebesgueCoveringDimensionLE X n

/-- A cone whose base is a finite-dimensional continuum. -/
def HasFiniteDimConeBase (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), NondegenerateContinuum Y ∧ FiniteDim Y ∧ ConeOver X Y

/-- A product of two nondegenerate continua. -/
def IsContinuumProduct (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y Z : Type) (_ : TopologicalSpace Y) (_ : TopologicalSpace Z),
    NondegenerateContinuum Y ∧ NondegenerateContinuum Z ∧ SameSpace X (Y × Z)

/-- Problem 589 (Problem 5). Is $C_n(S^1)$ a cone for some $n>2$? -/
@[category research open, question, AMS 54]
theorem problem_589 :
    ∃ n : ℕ, 2 < n ∧ IsCone (Multi Circle n) := by
  sorry

/-- Problem 589 (Problem 5), for every $n>2$. -/
@[category research open, question, AMS 54]
theorem problem_589_all :
    ∀ n : ℕ, 2 < n → IsCone (Multi Circle n) := by
  sorry

/-- Problem 590 (Problem 6). Can another finite graph give a cone or a product as $C_n(X)$? -/
@[category research open, question, AMS 54]
theorem problem_590 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ IsFiniteGraph X ∧
      ¬ IsSimpleOd X ∧ ¬ IsArc X ∧ ¬ IsSimpleClosedCurve X ∧
      ∃ n : ℕ, 1 < n ∧ (IsCone (Multi X n) ∨ IsContinuumProduct (Multi X n)) := by
  sorry

/-- Problem 591 (Problem 7). Can $C_n(X)$ have a finite-dimensional continuum as cone
base for a hereditarily decomposable $X$ outside the three specified classes? -/
@[category research open, question, AMS 54]
theorem problem_591 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ HereditarilyDecomposable X ∧
      ¬ IsSimpleOd X ∧ ¬ IsArc X ∧ ¬ IsSimpleClosedCurve X ∧
      ∃ n : ℕ, 1 < n ∧ HasFiniteDimConeBase (Multi X n) := by
  sorry

/-- Problem 592 (Problem 8). Can this happen for indecomposable $X$? -/
@[category research open, question, AMS 54]
theorem problem_592 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ Indecomposable X ∧
      ∃ n : ℕ, 1 < n ∧ HasFiniteDimConeBase (Multi X n) := by
  sorry

/-- Problem 593 (Problem 9). Can $C_n(X)$ split into two finite-dimensional continua
when $X$ is not an arc? -/
@[category research open, question, AMS 54]
theorem problem_593 :
    ∃ (X Y Z : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : TopologicalSpace Z),
      NondegenerateContinuum X ∧ ¬ IsArc X ∧ NondegenerateContinuum Y ∧ FiniteDim Y ∧
      NondegenerateContinuum Z ∧ FiniteDim Z ∧
      ∃ n : ℕ, 1 < n ∧ SameSpace (Multi X n) (Y × Z) := by
  sorry

/-- Problem 594 (Problem 10). Is the arc the only finite graph with $F_3(X)$ a product? -/
@[category research open, question, AMS 54]
theorem problem_594 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → IsFiniteGraph X →
      IsContinuumProduct (SymProduct X 3) → IsArc X := by
  sorry

/-- Problem 595 (Problem 11). Can a higher symmetric product of a finite graph split? -/
@[category research open, question, AMS 54]
theorem problem_595 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ IsFiniteGraph X ∧
      ∃ n : ℕ, 4 ≤ n ∧ IsContinuumProduct (SymProduct X n) := by
  sorry

/-- Problem 596 (Problem 12). Are arcs and simple $m$-ods the only finite graphs
whose $F_n(X)$ is a cone over a continuum for some $n ≥ 3$? -/
@[category research open, question, AMS 54]
theorem problem_596 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y), NondegenerateContinuum X →
      IsFiniteGraph X → NondegenerateContinuum Y → ∀ n : ℕ, 3 ≤ n →
        ConeOver (SymProduct X n) Y → IsSimpleOd X ∨ IsArc X := by
  sorry

/-- Problem 597 (Problem 13). Can $F_n(X)$ have a finite-dimensional continuum as
cone base even though $X$ is not a cone over any compactum? -/
@[category research open, question, AMS 54]
theorem problem_597 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ ¬ IsCone X ∧
      ∃ n : ℕ, 2 ≤ n ∧ HasFiniteDimConeBase (SymProduct X n) := by
  sorry

/-- A continuous mean fixes every singleton. -/
def IsMean {X : Type} [TopologicalSpace X] (m : SymProduct X 2 → X) : Prop :=
  Continuous m ∧ ∀ A : SymProduct X 2, ∀ x, A.val = {x} → m A = x

/-- Problem 598 (Problem 14). Does a monotone mean force a dendroid to be a dendrite? -/
@[category research open, question, AMS 54]
theorem problem_598 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → Dendroid X →
      ∀ m : SymProduct X 2 → X, IsMean m → (∀ x, IsConnected (m ⁻¹' {x})) → Dendrite X := by
  sorry

/-- Problem 599 (Problem 15). Does every tree admit an open mean? See also
J. J. Charatonik, *Selected problems in continuum theory*, Topology Proc. 27 (2003),
3.44 and Question 3.47, which clarify the simple $n$-od case. -/
@[category research open, question, AMS 54]
theorem problem_599 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → Dendrite X → IsFiniteGraph X →
      ∃ m : SymProduct X 2 → X, IsMean m ∧ IsOpenMap m := by
  sorry

/-- Problem 600 (Problem 16). Is there a dendrite other than a tree admitting an open mean? -/
@[category research open, question, AMS 54]
theorem problem_600 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ Dendrite X ∧
      ¬ IsFiniteGraph X ∧ ∃ m : SymProduct X 2 → X, IsMean m ∧ IsOpenMap m := by
  sorry

/-- Problem 601 (Problem 17). Can a continuum admit a mean but no confluent mean? -/
@[category research open, question, AMS 54]
theorem problem_601 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧
      (∃ m : SymProduct X 2 → X, IsMean m) ∧
      ¬ ∃ m : SymProduct X 2 → X, IsMean m ∧ Confluent m := by
  sorry

/-- All positive symmetric powers have the fixed point property. -/
def SymFPP (X : Type) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, 0 < n → HasFPP (SymProduct X n)

/-- Problem 603 (Problem 19). Does the fixed point property pass to all symmetric products
of a circle-like continuum? -/
@[category research open, question, AMS 54]
theorem problem_603 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → CircleLike X →
      HasFPP X → SymFPP X := by
  sorry

/-- Problem 604 (Problem 20). Does the fixed point property pass to the symmetric products
of a hereditarily indecomposable continuum? -/
@[category research open, question, AMS 54]
theorem problem_604 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      HereditarilyIndecomposable X → HasFPP X → ∀ n : ℕ, 2 ≤ n → HasFPP (SymProduct X n) := by
  sorry

/-- Problem 605 (Problem 21). Can a one-dimensional continuum with the fixed point property
have a symmetric product without it? -/
@[category research open, question, AMS 54]
theorem problem_605 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧
      HasLebesgueCoveringDimensionEq X 1 ∧ HasFPP X ∧ ¬ SymFPP X := by
  sorry

/-- Problem 606 (Problem 22). Does the fixed point property pass to all symmetric products
of a tree-like continuum? -/
@[category research open, question, AMS 54]
theorem problem_606 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → TreeLike X →
      HasFPP X → SymFPP X := by
  sorry

/-- Problem 607 (Problem 23). Can one symmetric product have the fixed point property
and another lack it? Higuera and Illanes give an example with $m=1$
(Topology Appl. 159 (2012), 1–6). -/
@[category research solved, question, AMS 54]
theorem problem_607 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧
      ∃ n m : ℕ, 1 < n ∧ 0 < m ∧ HasFPP (SymProduct X n) ∧ ¬ HasFPP (SymProduct X m) := by
  sorry

/-- Problem 608 (Problem 24). Can $X$ and $F_2(X)$ have the fixed point property while
$F_3(X)$ lacks it? -/
@[category research open, question, AMS 54]
theorem problem_608 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ HasFPP X ∧
      HasFPP (SymProduct X 2) ∧ ¬ HasFPP (SymProduct X 3) := by
  sorry

/-- Problem 609 (Problem 25). If $C(X)$ has the fixed point property, does every $C_n(X)$? -/
@[category research open, question, AMS 54]
theorem problem_609 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      HasFPP (Continua X) → ∀ n : ℕ, 0 < n → HasFPP (Multi X n) := by
  sorry

/-- Problem 610 (Problem 26). If every $F_n(X)$ has the fixed point property, does every
$C_n(X)$? -/
@[category research open, question, AMS 54]
theorem problem_610 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      SymFPP X → ∀ n : ℕ, 0 < n → HasFPP (Multi X n) := by
  sorry

/-- Problem 612 (Problem 28). If every $F_n(X)$ has the fixed point property, does $2^X$? -/
@[category research open, question, AMS 54]
theorem problem_612 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → SymFPP X →
      HasFPP (Hyperspace X) := by
  sorry

/-- Problem 613 (Problem 29). Do symmetric products of arc-like continua have the fixed point
property? Illanes proved the case $n=3$ (Comment. Math. Univ. Carolin. 50 (2009), 615–628). -/
@[category research open, question, AMS 54]
theorem problem_613 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → Chainable X →
      ∀ n : ℕ, 3 ≤ n → HasFPP (SymProduct X n) := by
  sorry

/-- Problem 614 (Problem 30). Does a continuous surjection between continua guarantee a
continuous surjection between their hyperspaces of subcontinua? -/
@[category research open, question, AMS 54]
theorem problem_614 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y →
      ∀ f : X → Y, Continuous f → Function.Surjective f →
        ∃ g : Continua X → Continua Y, Continuous g ∧ Function.Surjective g := by
  sorry

/-- Problem 615 (Problem 31). Is $C(C(X))$ always a continuous image of $C(X)$? -/
@[category research open, question, AMS 54]
theorem problem_615 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      ∃ f : Continua X → Continua (Continua X), Continuous f ∧ Function.Surjective f := by
  sorry

/-- In a unicoherent continuum, any two subcontinua covering the space have
connected intersection. -/
def Unicoherent (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsSubcontinuum A → IsSubcontinuum B → A ∪ B = univ → IsConnected (A ∩ B)

/-- Problem 616 (Problem 32). Can an indecomposable continuum have non-unicoherent $F_2(X)$? -/
@[category research open, question, AMS 54]
theorem problem_616 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ Indecomposable X ∧
      ¬ Unicoherent (SymProduct X 2) := by
  sorry

/-- Problem 617 (Problem 33). Can a hereditarily unicoherent continuum have non-unicoherent
$F_2(X)$? -/
@[category research open, question, AMS 54]
theorem problem_617 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧
      HereditarilyUnicoherent X ∧ ¬ Unicoherent (SymProduct X 2) := by
  sorry

/-- Problem 618 (Problem 34). Can this happen when $X$ is also hereditarily decomposable? -/
@[category research open, question, AMS 54]
theorem problem_618 :
    ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧
      HereditarilyUnicoherent X ∧ HereditarilyDecomposable X ∧ ¬ Unicoherent (SymProduct X 2) := by
  sorry

/-- Problem 619 (Problem 35). If $X$ has a planar neighborhood in $C(X)$, must it have a
neighborhood homeomorphic to the closed square? See *Continua $X$ for which $C(X)$ has
a plane neighborhood at the top*, Topology Proc. 44 (2014), 151–159. -/
@[category research solved, question, AMS 54]
theorem problem_619 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      ∀ p : Continua X, p.val = univ → (∃ D ∈ 𝓝 p, ∃ f : D → ℝ × ℝ, IsEmbedding f) →
        ∃ E ∈ 𝓝 p, SameSpace E (unitInterval × unitInterval) := by
  sorry

/-- Problem 621 (Problem 37). Does $F_2(X)$ determine a hereditarily indecomposable continuum
among all continua? -/
@[category research open, question, AMS 54]
theorem problem_621 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → HereditarilyIndecomposable X →
        SameSpace (SymProduct X 2) (SymProduct Y 2) → SameSpace X Y := by
  sorry

/-- Problem 622 (Problem 38). Does $C_2$ distinguish dendrites with closed endpoint sets?
Herrera-Carrasco, Illanes, López and Macías-Romero proved this in
*Dendrites with unique hyperspace $C_2(X)$*, Topology Appl. 156 (2009), 549–557. -/
@[category research solved, question, AMS 54]
theorem problem_622 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → Dendrite X → Dendrite Y →
        IsClosed (endpoints X) → IsClosed (endpoints Y) →
        SameSpace (Multi X 2) (Multi Y 2) → SameSpace X Y := by
  sorry

/-- Problem 623 (Problem 39). Does $F_n$ detect dendrites among continua for $n ≥ 3$? -/
@[category research open, question, AMS 54]
theorem problem_623 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → Dendrite X → ∀ n : ℕ, 3 ≤ n →
        SameSpace (SymProduct X n) (SymProduct Y n) → Dendrite Y := by
  sorry

/-- In a dendrite an ordinary point is a point of order two. -/
def ordinaryPoints (X : Type) [TopologicalSpace X] : Set X :=
  {x | Nonempty (ConnectedComponents ({x}ᶜ : Set X) ≃ Fin 2)}

/-- Problem 624 (Problem 40). Does $F_n$ distinguish dendrites with open sets of ordinary
points? We use the order-two convention of the corresponding $n=2$ result. -/
@[category research open, question, AMS 54]
theorem problem_624 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → Dendrite X → Dendrite Y →
        IsOpen (ordinaryPoints X) → IsOpen (ordinaryPoints Y) → ∀ n : ℕ, 3 ≤ n →
          SameSpace (SymProduct X n) (SymProduct Y n) → SameSpace X Y := by
  sorry

/-- A continuum compactifies the ray when it contains a dense copy of $[0,1)$. -/
def CompactifiesRay (X : Type) [TopologicalSpace X] : Prop :=
  ∃ f : Ico (0 : ℝ) 1 → X, IsEmbedding f ∧ DenseRange f

/-- Problem 625 (Problem 41). Does $F_3$ distinguish metric compactifications of the ray?
Illanes and Martínez-Montejano proved this for an ANR remainder
(Glas. Mat. Ser. III 44 (2009), Theorem 5.6). -/
@[category research open, question, AMS 54]
theorem problem_625 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → CompactifiesRay X → CompactifiesRay Y →
        SameSpace (SymProduct X 3) (SymProduct Y 3) → SameSpace X Y := by
  sorry

/-- Problem 626 (Problem 42). Does $F_n$ detect metric compactifications of the ray?
Illanes and Martínez-Montejano proved this for every $n$
(Glas. Mat. Ser. III 44 (2009), 457–478, Theorem 2.2). -/
@[category research solved, question, AMS 54]
theorem problem_626 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → CompactifiesRay X → ∀ n : ℕ, 1 < n →
        SameSpace (SymProduct X n) (SymProduct Y n) → CompactifiesRay Y := by
  sorry

/-- Problem 627 (Problem 43). Does the second symmetric product of every finite graph
embed into four-dimensional Euclidean space? -/
@[category research open, question, AMS 54]
theorem problem_627 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → IsFiniteGraph X →
      ∃ f : SymProduct X 2 → Fin 4 → ℝ, IsEmbedding f := by
  sorry

/-- Every subcontinuum is arcwise connected. -/
def HereditarilyArcwiseConnected (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsSubcontinuum A → ArcwiseConnected A

/-- Problem 628 (Problem 44). Is hereditary arcwise connectedness a sequential decreasing
Whitney property? As on p. 286 the levels approach $t$ from above. -/
@[category research open, question, AMS 54]
theorem problem_628 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      ∀ (μ : Continua X → ℝ) (p : Continua X), IsWhitney μ → p.val = univ →
        ∀ (t : ℝ) (s : ℕ → ℝ), 0 ≤ t → (∀ n, s n ∈ Ioo t (μ p)) →
          Filter.Tendsto s Filter.atTop (𝓝 t) →
          (∀ n, HereditarilyArcwiseConnected (μ ⁻¹' {s n})) →
          HereditarilyArcwiseConnected (μ ⁻¹' {t}) := by
  sorry

/-- The hyperspace of arcs and singletons. -/
abbrev ArcsAndPoints (X : Type) [TopologicalSpace X] :=
  {A : Set X // IsArc A ∨ ∃ x, A = {x}}

/-- Problem 629 (Problem 45). If $F_2(X)$ is homeomorphic to the space of arcs and singletons
of a dendroid, must it be a dendrite? -/
@[category research open, question, AMS 54]
theorem problem_629 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → Dendroid X →
      SameSpace (SymProduct X 2) (ArcsAndPoints X) → Dendrite X := by
  sorry

/-- Problem 630 (Problem 46). For hereditarily indecomposable $X$, is every self-homeomorphism
of $2^X$ induced by a self-homeomorphism of $X$? -/
@[category research open, question, AMS 54]
theorem problem_630 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → HereditarilyIndecomposable X →
      ∀ F : Hyperspace X ≃ₜ Hyperspace X, ∃ f : X ≃ₜ X, ∀ A, (F A).val = f '' A.val := by
  sorry

/-- Problem 631 (Problem 47). Is $F_n(X)$ zero-dimensional closed set aposyndetic?
Illanes and Martínez-Montejano proved this even for $n=2$ in *Zero-dimensional
closed set aposyndesis and symmetric products*, Houston J. Math. 37 (2011). -/
@[category research solved, question, AMS 54]
theorem problem_631 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → ∀ n : ℕ, 3 ≤ n →
      ∀ A : Set (SymProduct X n), IsClosed A → HasLebesgueCoveringDimensionLE A 0 →
        ∀ p ∉ A, ∃ M : Set (SymProduct X n), IsSubcontinuum M ∧ p ∈ interior M ∧ Disjoint M A := by
  sorry

/-- Problem 632 (Problem 48). Can $C_n(X)$ and $C_m(Y)$ be homeomorphic for $1<n<m$
when $C(X)$ is finite-dimensional? -/
@[category research open, question, AMS 54]
theorem problem_632 :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X ∧ NondegenerateContinuum Y ∧ FiniteDim (Continua X) ∧
      ∃ n m : ℕ, 1 < n ∧ n < m ∧ SameSpace (Multi X n) (Multi Y m) := by
  sorry

/-- Problem 633 (Problem 49). Can distinct continua have homeomorphic finite-dimensional
$n$-fold hyperspaces? -/
@[category research open, question, AMS 54]
theorem problem_633 :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X ∧ NondegenerateContinuum Y ∧ ¬ SameSpace X Y ∧
      ∃ n : ℕ, 1 < n ∧ FiniteDim (Multi X n) ∧ SameSpace (Multi X n) (Multi Y n) := by
  sorry

/-- $K(X)$ consists of the families $C(p,X)$ of all subcontinua containing a given
point. Its topology is induced by the Vietoris topology on sets of subcontinua. -/
abbrev PointFamilies (X : Type) [TopologicalSpace X] :=
  {A : Set (Continua X) // ∃ p : X, A = {B | p ∈ B.val}}

/-- Problem 635 (Problem 51). Can another continuum have the same $K$ as a simple triod? -/
@[category research open, question, AMS 54]
theorem problem_635 :
    ∀ (T : Type) (_ : TopologicalSpace T), NondegenerateContinuum T → ConeOver T (Fin 3) →
      ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ ¬ SameSpace X T ∧
        SameSpace (PointFamilies X) (PointFamilies T) := by
  sorry

/-- Problem 635 (Problem 51). Must such a continuum be indecomposable? -/
@[category research open, question, AMS 54]
theorem problem_635_indecomposable :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → ConeOver Y (Fin 3) → ¬ SameSpace X Y →
        SameSpace (PointFamilies X) (PointFamilies Y) → Indecomposable X := by
  sorry

/-- Problem 636 (Problem 52). For every finite graph $G$, can another continuum have
the same $K$ as $G$? -/
@[category research open, question, AMS 54]
theorem problem_636 :
    ∀ (G : Type) (_ : TopologicalSpace G), NondegenerateContinuum G → IsFiniteGraph G →
      ∃ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X ∧ ¬ SameSpace X G ∧
        SameSpace (PointFamilies X) (PointFamilies G) := by
  sorry

/-- Problem 636 (Problem 52). Must such a continuum be indecomposable? -/
@[category research open, question, AMS 54]
theorem problem_636_indecomposable :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → IsFiniteGraph Y → ¬ SameSpace X Y →
        SameSpace (PointFamilies X) (PointFamilies Y) → Indecomposable X := by
  sorry

/-- Problem 637 (Problem 53). Can every continuum occur as the remainder of uncountably many
pairwise non-homeomorphic metric compactifications of the ray? See *Uncountable families
of metric compactifications of the ray*, Topology Appl. 173 (2014), 28–31. -/
@[category research solved, question, AMS 54]
theorem problem_637 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      ∃ (ι : Type) (Y : ι → Type) (_ : ∀ i, TopologicalSpace (Y i)), Uncountable ι ∧
        (∀ i, NondegenerateContinuum (Y i) ∧ ∃ f : Ico (0 : ℝ) 1 → Y i,
          IsEmbedding f ∧ DenseRange f ∧ SameSpace X ((range f)ᶜ : Set (Y i))) ∧
        ∀ i j, i ≠ j → ¬ SameSpace (Y i) (Y j) := by
  sorry

end OpenProblemsInTopologyII.Chapter32
