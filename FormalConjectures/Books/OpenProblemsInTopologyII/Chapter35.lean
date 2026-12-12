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
# Open problems on dendroids

*Reference:* V. Martínez-de-la-Vega and J. M. Martínez-Montejano, *Open problems on
dendroids*, in E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007,
Chapter 35, pp. 319–334.

The topology on hyperspaces is the Vietoris topology, induced on nonempty closed
subsets of a compact metric space by the Hausdorff metric.

* [MM16] V. Martínez-de-la-Vega and C. Mouron, *Monotone classes of dendrites*,
  Canad. J. Math. 68 (2016), 675–697.
* [NM] J. A. Naranjo-Murillo, *Examples concerning means on dendroids of
  generalized type N*, Topology Appl. 301, 107532, https://doi.org/10.1016/j.topol.2020.107532
* [S14] J. Bobok, R. Marciňa, P. Pyrih and B. Vejnar, *Union of shore sets in a dendroid*,
  Topology Appl. 161 (2014), 206–214,
  https://doi.org/10.1016/j.topol.2013.10.020
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter35

open ContinuumTheory Topology TopologicalSpace Set Filter

/-- A finite tree is a dendrite with finitely many endpoints. -/
def FiniteTree (X : Type*) [TopologicalSpace X] : Prop :=
  Dendrite X ∧ (endpoints X).Finite

/-- Problem 701 (Problem 1). Can one retract each dendroid onto a subtree
with all fibers of diameter less than any prescribed positive bound? Cauty,
Charatonik and Smith announced a stronger result in *Approximation of dendroids
by trees* (2008). We retain the open status in view of the reservations in
R. Mańka, Topology Proc. 39 (2012), p. 121, following Theorem 3.6. -/
@[category research open, question, AMS 54]
theorem problem_701 :
    ∀ (X : Type) (_ : MetricSpace X), Dendroid X → ∀ ε : ℝ, 0 < ε →
      ∃ (T : Set X) (r : X → T), FiniteTree T ∧ Continuous r ∧ (∀ x : T, r x = x) ∧
        ∀ t : T, Metric.diam (r ⁻¹' {t}) < ε := by
  sorry

/-- In a dendroid the intersection of all subcontinua containing $p$ and $q$
is the unique arc joining them, with a singleton allowed when $p=q$. -/
def spanArc {X : Type*} [TopologicalSpace X] (p q : X) : Set X :=
  {x | ∀ A : Set X, IsSubcontinuum A → p ∈ A → q ∈ A → x ∈ A}

/-- At least $n$ nondegenerate arcs meet pairwise just at $p$. -/
def HasArms {X : Type*} [TopologicalSpace X] (p : X) (n : ℕ) : Prop :=
  ∃ q : Fin n → X, (∀ i, q i ≠ p) ∧
    ∀ i j, i ≠ j → spanArc p (q i) ∩ spanArc p (q j) = {p}

/-- The ramification points of a dendroid. -/
def branchPoints (X : Type*) [TopologicalSpace X] : Set X :=
  {p | HasArms p 3}

/-- The dendrites in Theorem 3.1 have discrete ramification points of order three. -/
def HasDiscreteTripleBranching (X : Type*) [TopologicalSpace X] : Prop :=
  DiscreteTopology (branchPoints X) ∧ ∀ p ∈ branchPoints X, ¬ HasArms p 4

/-- Problem 703 (Problem 3). Does every monotonely homogeneous nondegenerate
dendrite contain a copy of $L_0$? By [10, Theorem 2.20(g,h)] this is equivalent
to containing every dendrite with discrete ramification points of order three. -/
@[category research open, question, AMS 54]
theorem problem_703 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendrite X → Nontrivial X →
      (∀ p q : X, ∃ f : X → X, Continuous f ∧ Function.Surjective f ∧
        (∀ y, IsConnected (f ⁻¹' {y})) ∧ f p = q) →
      ∀ (Y : Type) (_ : TopologicalSpace Y), Dendrite Y → HasDiscreteTripleBranching Y →
        ∃ g : Y → X, IsEmbedding g := by
  sorry

/-- The images of any two components of the preimage of a subcontinuum
are comparable by inclusion. -/
def SemiConfluent {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ K : Set Y, IsSubcontinuum K → ∀ x ∈ f ⁻¹' K, ∀ y ∈ f ⁻¹' K,
    let C := fun z => f '' connectedComponentIn (f ⁻¹' K) z
    C x ⊆ C y ∨ C y ⊆ C x

/-- Problem 709 (Problem 8). Does a semi-confluent surjection between dendrites
give an embedding in the other direction if the target has a discrete set of
ramification points, each of order three? -/
@[category research open, question, AMS 54]
theorem problem_709 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      Dendrite X → Dendrite Y → HasDiscreteTripleBranching Y →
      ∀ f : X → Y, Continuous f → Function.Surjective f → SemiConfluent f →
        ∃ g : Y → X, IsEmbedding g := by
  sorry

/-- There is a continuous surjection with connected point inverses. -/
def MapsMonotonelyOnto (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ f : X → Y, Continuous f ∧ Function.Surjective f ∧ ∀ y, IsConnected (f ⁻¹' {y})

/-- Problem 710 (Problem 9, first question). For fixed $Y$ as in Theorem 3.1,
does the implication in [2, Question 3.7] force $X$ to be a dendrite? Take
$X$ to be the square and $Y$ the unit interval. Projection is monotone and
the bottom edge is a copy of $Y$, yet the square contains a simple closed curve. -/
@[category research solved, question, AMS 54]
theorem problem_710 :
    ¬ ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      MetricContinuum X → Dendrite Y → HasDiscreteTripleBranching Y →
      (MapsMonotonelyOnto X Y → ∃ g : Y → X, IsEmbedding g) → Dendrite X := by
  sorry

/-- Problem 711 (Problem 10). Suppose $Y$ embeds in every dendrite that maps
monotonically onto it. Must $Y$ be an arc or have discrete ramification points? -/
@[category research open, question, AMS 54]
theorem problem_711 :
    ∀ (Y : Type) (_ : TopologicalSpace Y), Dendrite Y →
      (∀ (X : Type) (_ : TopologicalSpace X), Dendrite X → MapsMonotonelyOnto X Y →
        ∃ g : Y → X, IsEmbedding g) → IsArc Y ∨ DiscreteTopology (branchPoints Y) := by
  sorry

/-- Every neighborhood of a nonwandering point meets a positive iterate of itself. -/
def nonwandering {X : Type*} [TopologicalSpace X] (f : X → X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∃ n : ℕ, 0 < n ∧ f^[n] y ∈ U}

/-- Problem 713 (Problem 12). Can a tree map have infinitely many nonwandering
points and only finitely many periodic points? A finite periodic set is closed,
so every chain recurrent point, in particular every nonwandering point, is
periodic by T. Li and X. Ye, *Chain recurrent points of a tree map*,
Bull. Austral. Math. Soc. 59 (1999), 181–186. -/
@[category research solved, question, AMS 37 54]
theorem problem_713 :
    ¬ ∃ (X : Type) (_ : TopologicalSpace X) (f : X → X), FiniteTree X ∧
      Continuous f ∧ (nonwandering f).Infinite ∧ (Function.periodicPts f).Finite := by
  sorry

/-- Problem 714 (Problem 13). Do periodic and nonwandering sets of tree maps
always have the same cardinality? The Feigenbaum quadratic interval map has
finitely many periodic points of each period, but an invariant Cantor set on
which it acts as the dyadic adding machine. See B. Hasselblatt and A. Katok,
*A First Course in Dynamics*, Theorem 11.3.11. -/
@[category research solved, question, AMS 37 54]
theorem problem_714 :
    ¬ ∀ (X : Type) (_ : TopologicalSpace X), FiniteTree X →
      ∀ f : X → X, Continuous f →
        Cardinal.mk (Function.periodicPts f) = Cardinal.mk (nonwandering f) := by
  sorry

/-- Problem 718 (Conjecture 3.7). The characterization of isolated dendrites
requested in Problem 717 (Problem 16), established in [MM16]. -/
@[category research solved, AMS 54]
theorem problem_718 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendrite X →
      ((∀ (Y : Type) (_ : TopologicalSpace Y), MetricContinuum Y →
        MapsMonotonelyOnto X Y → MapsMonotonelyOnto Y X → Nonempty (X ≃ₜ Y)) ↔
        (branchPoints X).Finite) := by
  sorry

/-- A map onto a dendroid whose fibers all have one or two elements. -/
def MapsOntoDendroid (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (f : X → Y), Dendroid Y ∧
    Continuous f ∧ Function.Surjective f ∧ ∀ y, (f ⁻¹' {y}).encard ≤ 2

/-- Problem 720 (Problem 18). Can an indecomposable continuum map onto a
dendroid with at most two points in each fiber? The source is nondegenerate. -/
@[category research open, question, AMS 54]
theorem problem_720 :
    ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧ Nontrivial X ∧
      Indecomposable X ∧ MapsOntoDendroid X := by
  sorry

/-- Problem 721 (Problem 19). For a chainable continuum, is hereditary
decomposability equivalent to the existence of such a surjection? -/
@[category research open, question, AMS 54]
theorem problem_721 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Chainable X →
      ((∀ A : Set X, IsSubcontinuum A → A.Nontrivial → ¬ Indecomposable A) ↔
        MapsOntoDendroid X) := by
  sorry

/-- A deformation starts at the identity. -/
def IsDeformation {X : Type*} [TopologicalSpace X] (H : X × unitInterval → X) : Prop :=
  Continuous H ∧ ∀ x, H (x, 0) = x

/-- The kernel $K(X)$ consists of all points hit by every final map of a deformation.
Its nonempty subsets are precisely the homotopically steady subsets. -/
def steadinessKernel (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ∀ H : X × unitInterval → X, IsDeformation H → ∃ y, H (y, 1) = x}

/-- Problem 723 (Problem 21). Does every noncontractible dendroid have a
nonempty kernel of steadiness? -/
@[category research open, question, AMS 54]
theorem problem_723 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → ¬ ContractibleSpace X →
      (steadinessKernel X).Nonempty := by
  sorry

/-- Problem 724 (Problem 22a). Does a homotopically fixed subset imply the
existence of a steady subset? At time zero every point of $A$ is already attained. -/
@[category research open, question, AMS 54]
theorem problem_724 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X →
      ∀ A : Set X, A.Nonempty → A ≠ univ →
      (∀ H : X × unitInterval → X, IsDeformation H → ∀ x ∈ A, ∀ t, H (x, t) ∈ A) →
        (steadinessKernel X).Nonempty := by
  sorry

/-- Upper topological limit of a sequence of sets. -/
def upperLimit {X : Type*} [TopologicalSpace X] (C : ℕ → Set X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, (U ∩ C n).Nonempty}

/-- Lower topological limit of a sequence of sets. -/
def lowerLimit {X : Type*} [TopologicalSpace X] (C : ℕ → Set X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, (U ∩ C n).Nonempty}

/-- An $R_i$-continuum for some $i=1,2,3$. The first disjunct includes the
case $i=2$ since a convergent sequence has its limit as upper limit. -/
def IsRContinuum {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  IsSubcontinuum A ∧ A ≠ univ ∧ ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧
    ∃ u v : ℕ → U,
      let C := fun n => connectedComponentIn U (u n)
      let D := fun n => connectedComponentIn U (v n)
      A = upperLimit C ∩ upperLimit D ∨ A = lowerLimit C

/-- Problem 725 (Problem 22b). Must an $R_i$-continuum contain a nonempty
homotopically steady subset? -/
@[category research open, question, AMS 54]
theorem problem_725 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X →
      ∀ A : Set X, IsRContinuum A → (A ∩ steadinessKernel X).Nonempty := by
  sorry

/-- Problem 726 (Problem 23). Is the quotient collapsing the nondegenerate
kernel of steadiness contractible? A continuous surjection from compact $X$
onto Hausdorff $Y$ with exactly the stated identifications realizes this quotient. -/
@[category research open, question, AMS 54]
theorem problem_726 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → (steadinessKernel X).Nontrivial →
      ∀ (Y : Type) (_ : TopologicalSpace Y), T2Space Y →
      ∀ f : X → Y, Continuous f → Function.Surjective f →
        (∀ x y, f x = f y ↔ x = y ∨ x ∈ steadinessKernel X ∧ y ∈ steadinessKernel X) →
          ContractibleSpace Y := by
  sorry

/-- Problem 727 (Problem 24). Does a $Q$-point prevent contractibility? For
each term $u_n$ the arc to $v_n$ is irreducible between $u_n$ and the upper
limit $A$ exactly when it meets $A$ only at its endpoint $v_n$. -/
@[category research open, question, AMS 54]
theorem problem_727 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X →
      ∀ (p : X) (u : ℕ → X), Tendsto u atTop (𝓝 p) →
        let A := upperLimit (fun n => spanArc p (u n))
        A ≠ {p} →
        (∀ v : ℕ → X, (∀ n, spanArc (u n) (v n) ∩ A = {v n}) → Tendsto v atTop (𝓝 p)) →
          ¬ ContractibleSpace X := by
  sorry

/-- For each $x$, arcs from some root $p$ to a sequence converging to $x$
always converge to the arc from $p$ to $x$. The root may depend on $x$. -/
def PointwiseSmooth (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ p : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) →
    upperLimit (fun n => spanArc p (u n)) = spanArc p x ∧
    lowerLimit (fun n => spanArc p (u n)) = spanArc p x

/-- A continuum is hereditarily contractible if every subcontinuum is contractible. -/
def HereditarilyContractible (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsSubcontinuum A → ContractibleSpace A

/-- Problem 728 (Problem 25). Is every pointwise smooth dendroid
hereditarily contractible? -/
@[category research open, question, AMS 54]
theorem problem_728 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → PointwiseSmooth X →
      HereditarilyContractible X := by
  sorry

attribute [local instance] TopologicalSpace.vietoris

/-- Problem 730 (Problem 27). Does $C(X)$ have the fixed point property?
The authors note that an affirmative answer to Problem 701 would settle all
three parts of Problem 27 (730–732). -/
@[category research open, question, AMS 54]
theorem problem_730 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → HasFPP (Continua X) := by
  sorry

/-- Problem 731 (Problem 27). Does $2^X$ have the fixed point property? -/
@[category research open, question, AMS 54]
theorem problem_731 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → HasFPP (Hyperspace X) := by
  sorry

/-- Problem 732 (Problem 27). Does the space of nonempty subsets of a dendroid
of cardinality at most $n$ have the fixed point property for every positive $n$? -/
@[category research open, question, AMS 54]
theorem problem_732 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → ∀ n : ℕ, 0 < n →
      HasFPP {A : Set X // A.Nonempty ∧ A.encard ≤ n} := by
  sorry

/-- A retraction from $2^X$ to the copy of $X$ consisting of singletons. -/
def AdmitsRetraction (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ r : Hyperspace X → X, Continuous r ∧ ∀ (A : Hyperspace X) (x : X), A.val = {x} → r A = x

/-- Problem 737 (Problem 32). Is every dendroid with the property of Kelley
a retract of its hyperspace of nonempty closed subsets? -/
@[category research open, question, AMS 54]
theorem problem_737 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → HasKelley X →
      AdmitsRetraction X := by
  sorry

/-- A mean is a continuous, symmetric, idempotent binary operation. -/
def IsMean {X : Type*} [TopologicalSpace X] (m : X × X → X) : Prop :=
  Continuous m ∧ (∀ x, m (x, x) = x) ∧ ∀ x y, m (x, y) = m (y, x)

/-- Existence of a mean. -/
def HasMean (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ m : X × X → X, IsMean m

/-- Existence of an associative mean. -/
def HasAssociativeMean (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ m : X × X → X, IsMean m ∧ ∀ x y z, m (x, m (y, z)) = m (m (x, y), z)

/-- Problem 740 (Problem 34). Is there a dendroid with a mean but without
a retraction from $2^X$ onto $X$? -/
@[category research open, question, AMS 54]
theorem problem_740 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dendroid X ∧ HasMean X ∧ ¬ AdmitsRetraction X := by
  sorry

/-- For a dendroid, each arc can be subdivided into small subarcs, with a
uniform bound on their number depending only on the diameter threshold. -/
def UniformlyArcwiseConnected (X : Type*) [MetricSpace X] : Prop :=
  ArcwiseConnected X ∧ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
    ∀ f : unitInterval → X, IsEmbedding f → ∃ t : Fin (n + 1) → unitInterval,
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, Metric.diam (f '' Icc (t i.castSucc) (t i.succ)) < ε

/-- Problem 741 (Problem 35). Must a dendroid admitting a mean be uniformly
arcwise connected? -/
@[category research open, question, AMS 54]
theorem problem_741 :
    ∀ (X : Type) (_ : MetricSpace X), Dendroid X → HasMean X →
      UniformlyArcwiseConnected X := by
  sorry

/-- Problem 742 (Problem 36). Does the property of Kelley suffice for the
existence of a mean on a dendroid? -/
@[category research open, question, AMS 54]
theorem problem_742 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → HasKelley X → HasMean X := by
  sorry

/-- Problem 743 (Problem 37). Does a locally connected continuum admitting a
mean also admit an associative mean? -/
@[category research open, question, AMS 54]
theorem problem_743 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → LocallyConnectedSpace X →
      HasMean X → HasAssociativeMean X := by
  sorry

/-- Problem 744 (Problem 37). Is a locally connected continuum with an associative
mean an absolute retract? Theorem 9.1 identifies the conclusion with the existence
of a retraction from $2^X$. -/
@[category research open, question, AMS 54]
theorem problem_744 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → LocallyConnectedSpace X →
      HasAssociativeMean X → AdmitsRetraction X := by
  sorry

/-- A selection assigns to each subcontinuum a point in it, continuously. -/
def IsSelection {X : Type*} [TopologicalSpace X] (s : Continua X → X) : Prop :=
  Continuous s ∧ ∀ A, s A ∈ A.val

/-- The existence of a selection on the entire hyperspace of subcontinua. -/
def Selectible (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ s : Continua X → X, IsSelection s

/-- Problem 746 (Problem 39). Does every selectible dendroid admit a mean?
The smooth dendroid of [12, Example 5.52] has no mean, but admits a rigid
selection by Theorem 10.2. References here and below are as in the chapter. -/
@[category research solved, question, AMS 54]
theorem problem_746 :
    ¬ ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → Selectible X → HasMean X := by
  sorry

/-- Problem 747 (Problem 39). Does every contractible dendroid admit a mean?
The example in [12, Example 5.52] is smooth and hence contractible
by [13, Corollary 12]. -/
@[category research solved, question, AMS 54]
theorem problem_747 :
    ¬ ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → ContractibleSpace X →
      HasMean X := by
  sorry

/-- A continuum is planable if it admits a topological embedding in the plane. -/
def Planable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : X → ℝ × ℝ, IsEmbedding f

/-- A fan has a unique ramification point. -/
def Fan (X : Type*) [TopologicalSpace X] : Prop :=
  Dendroid X ∧ ∃! p, p ∈ branchPoints X

/-- Problem 750 (Problem 41a). Is there a planable, contractible dendroid
without a selection? Such an example is given in [NM]. -/
@[category research solved, question, AMS 54]
theorem problem_750 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dendroid X ∧ ContractibleSpace X ∧
      ¬ Selectible X ∧ Planable X := by
  sorry

/-- Problem 751 (Problem 41b). Can a hereditarily contractible dendroid fail
to admit a selection? -/
@[category research open, question, AMS 54]
theorem problem_751 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dendroid X ∧ ContractibleSpace X ∧
      ¬ Selectible X ∧ HereditarilyContractible X := by
  sorry

/-- Problem 752 (Problem 41c). Can a contractible fan fail to admit a selection? -/
@[category research open, question, AMS 54]
theorem problem_752 :
    ∃ (X : Type) (_ : TopologicalSpace X), Fan X ∧ ContractibleSpace X ∧ ¬ Selectible X := by
  sorry

/-- Problem 753 (Problem 42). Does every finite tree admit an open selection? -/
@[category research open, question, AMS 54]
theorem problem_753 :
    ∀ (X : Type) (_ : TopologicalSpace X), FiniteTree X →
      ∃ s : Continua X → X, IsSelection s ∧ IsOpenMap s := by
  sorry

/-- Problem 754 (Problem 43). Can a dendroid that fails to be locally connected
admit an open selection? -/
@[category research open, question, AMS 54]
theorem problem_754 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dendroid X ∧ ¬ LocallyConnectedSpace X ∧
      ∃ s : Continua X → X, IsSelection s ∧ IsOpenMap s := by
  sorry

open scoped lp

/-- Problem 755 (Problem 44, specific question). Is the space of selections
of a nondegenerate dendrite homeomorphic to $\ell_2$? The compact-open
topology here agrees with uniform convergence on the compact hyperspace. -/
@[category research open, question, AMS 54]
theorem problem_755 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendrite X → Nontrivial X →
      Nonempty ({s : C(Continua X, X) // ∀ A, s A ∈ A.val} ≃ₜ ℓ²(ℕ, ℝ)) := by
  sorry

/-- Upper limits of arcs from a fixed root to converging sequences are arcs.
A constant sequence at the root gives a degenerate arc. -/
def SemiSmooth (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ p : X, ∀ (x : X) (u : ℕ → X), Tendsto u atTop (𝓝 x) →
    let A := upperLimit (fun n => spanArc p (u n))
    IsArc A ∨ A = {p}

/-- Lower limits of arcs from a fixed root are again arcs from that root. -/
def WeaklySmooth (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ p : X, ∀ (x : X) (u : ℕ → X), Tendsto u atTop (𝓝 x) →
    ∃ b : X, lowerLimit (fun n => spanArc p (u n)) = spanArc p b

/-- A common model belongs to the class and maps onto every member. -/
def HasCommonModel (P : ∀ X : Type, TopologicalSpace X → Prop) : Prop :=
  ∃ (X : Type) (t : TopologicalSpace X), P X t ∧
    ∀ (Y : Type) (s : TopologicalSpace Y), P Y s →
      ∃ f : X → Y, Continuous f ∧ Function.Surjective f

/-- A universal element belongs to the class and contains a copy of every member. -/
def HasUniversalElement (P : ∀ X : Type, TopologicalSpace X → Prop) : Prop :=
  ∃ (X : Type) (t : TopologicalSpace X), P X t ∧
    ∀ (Y : Type) (s : TopologicalSpace Y), P Y s → ∃ f : Y → X, IsEmbedding f

/-- In a given class, nonplanability can be tested by a finite family of forbidden
subspaces, each of which belongs to that class. -/
def FinitelyManyObstructions (P : ∀ X : Type, TopologicalSpace X → Prop) : Prop :=
  ∃ (n : ℕ) (F : Fin n → Type) (t : ∀ i, TopologicalSpace (F i)),
    (∀ i, P (F i) (t i)) ∧ ∀ (X : Type) (s : TopologicalSpace X), P X s →
      (¬ Planable X ↔ ∃ (i : Fin n) (f : F i → X), IsEmbedding f)

/-- Problem 756 (Problem 45, class (a)). Do dendroids
have a common model? -/
@[category research open, question, AMS 54]
theorem problem_756_a :
    HasCommonModel (fun X _ => Dendroid X) := by
  sorry

/-- Problem 756 (Problem 45, class (b)). Do fans
have a common model? -/
@[category research open, question, AMS 54]
theorem problem_756_b :
    HasCommonModel (fun X _ => Fan X) := by
  sorry

/-- Problem 756 (Problem 45, class (e)). Do semi-smooth dendroids
have a common model? -/
@[category research open, question, AMS 54]
theorem problem_756_e :
    HasCommonModel (fun X _ => Dendroid X ∧ SemiSmooth X) := by
  sorry

/-- Problem 756 (Problem 45, class (f)). Do semi-smooth fans
have a common model? -/
@[category research open, question, AMS 54]
theorem problem_756_f :
    HasCommonModel (fun X _ => Fan X ∧ SemiSmooth X) := by
  sorry

/-- Problem 757 (Problem 46, class (b)). Do fans
have a universal element? -/
@[category research open, question, AMS 54]
theorem problem_757_b :
    HasUniversalElement (fun X _ => Fan X) := by
  sorry

/-- Problem 757 (Problem 46, class (e)). Do semi-smooth dendroids
have a universal element? -/
@[category research open, question, AMS 54]
theorem problem_757_e :
    HasUniversalElement (fun X _ => Dendroid X ∧ SemiSmooth X) := by
  sorry

/-- Problem 757 (Problem 46, class (f)). Do semi-smooth fans
have a universal element? -/
@[category research open, question, AMS 54]
theorem problem_757_f :
    HasUniversalElement (fun X _ => Fan X ∧ SemiSmooth X) := by
  sorry

/-- Problem 757 (Problem 46, class (g)). Do weakly smooth dendroids
have a universal element? -/
@[category research open, question, AMS 54]
theorem problem_757_g :
    HasUniversalElement (fun X _ => Dendroid X ∧ WeaklySmooth X) := by
  sorry

/-- Problem 757 (Problem 46, class (h)). Do weakly smooth fans
have a universal element? -/
@[category research open, question, AMS 54]
theorem problem_757_h :
    HasUniversalElement (fun X _ => Fan X ∧ WeaklySmooth X) := by
  sorry

/-- Problem 757 (Problem 46, class (i)). Do pointwise smooth dendroids
have a universal element? -/
@[category research open, question, AMS 54]
theorem problem_757_i :
    HasUniversalElement (fun X _ => Dendroid X ∧ PointwiseSmooth X) := by
  sorry

/-- Problem 757 (Problem 46, class (j)). Do uniformly arcwise connected
dendroids have a universal element? -/
@[category research open, question, AMS 54]
theorem problem_757_j :
    ∃ (X : Type) (_ : MetricSpace X), Dendroid X ∧ UniformlyArcwiseConnected X ∧
      ∀ (Y : Type) (_ : MetricSpace Y), Dendroid Y → UniformlyArcwiseConnected Y →
        ∃ f : Y → X, IsEmbedding f := by
  sorry

/-- Problem 757 (Problem 46, class (k)). Do uniformly arcwise connected
fans have a universal element? -/
@[category research open, question, AMS 54]
theorem problem_757_k :
    ∃ (X : Type) (_ : MetricSpace X), Fan X ∧ UniformlyArcwiseConnected X ∧
      ∀ (Y : Type) (_ : MetricSpace Y), Fan Y → UniformlyArcwiseConnected Y →
        ∃ f : Y → X, IsEmbedding f := by
  sorry

/-- Problem 759 (Problem 48, class (e)). Do semi-smooth dendroids
have a finite family of obstructions to planability? -/
@[category research open, question, AMS 54]
theorem problem_759_e :
    FinitelyManyObstructions (fun X _ => Dendroid X ∧ SemiSmooth X) := by
  sorry

/-- Problem 759 (Problem 48, class (f)). Do semi-smooth fans
have a finite family of obstructions to planability? -/
@[category research open, question, AMS 54]
theorem problem_759_f :
    FinitelyManyObstructions (fun X _ => Fan X ∧ SemiSmooth X) := by
  sorry

/-- Problem 759 (Problem 48, class (g)). Do weakly smooth dendroids
have a finite family of obstructions to planability? -/
@[category research open, question, AMS 54]
theorem problem_759_g :
    FinitelyManyObstructions (fun X _ => Dendroid X ∧ WeaklySmooth X) := by
  sorry

/-- Problem 759 (Problem 48, class (h)). Do weakly smooth fans
have a finite family of obstructions to planability? -/
@[category research open, question, AMS 54]
theorem problem_759_h :
    FinitelyManyObstructions (fun X _ => Fan X ∧ WeaklySmooth X) := by
  sorry

/-- Problem 759 (Problem 48, class (i)). Do pointwise smooth dendroids
have a finite family of obstructions to planability? -/
@[category research open, question, AMS 54]
theorem problem_759_i :
    FinitelyManyObstructions (fun X _ => Dendroid X ∧ PointwiseSmooth X) := by
  sorry

/-- Problem 760 (Problem 49). Can the endpoint set fail to be $G_{\delta\sigma\delta}$?
J. Nikiel and E. D. Tymchatyn construct even a non-Borel example in *Sets of end-points
and ramification points in dendroids*, Fund. Math. 138 (1991), 139–146. -/
@[category research solved, question, AMS 54]
theorem problem_760 :
    ∃ (X : Type) (_ : TopologicalSpace X), Dendroid X ∧
      ¬ ∃ A : ℕ → ℕ → Set X, (∀ n m, IsGδ (A n m)) ∧ endpoints X = ⋂ n, ⋃ m, A n m := by
  sorry

/-- Problem 761 (Problem 50). Is planability preserved by open surjections
between dendroids? -/
@[category research open, question, AMS 54]
theorem problem_761 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      Dendroid X → Dendroid Y → Planable X →
      ∀ f : X → Y, Continuous f → IsOpenMap f → Function.Surjective f → Planable Y := by
  sorry

/-- Problem 762 (Problem 50). Is planability preserved by open surjections
between fans? -/
@[category research open, question, AMS 54]
theorem problem_762 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      Fan X → Fan Y → Planable X →
      ∀ f : X → Y, Continuous f → IsOpenMap f → Function.Surjective f → Planable Y := by
  sorry

/-- A shore set can be avoided by subcontinua arbitrarily close to $X$ in the
Hausdorff metric. Compactness makes the pointwise distance bound uniform. -/
def IsShore {X : Type*} [MetricSpace X] (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : Set X, IsSubcontinuum B ∧ Disjoint B A ∧
    ∀ x : X, ∃ b ∈ B, dist x b < ε

/-- Problem 763 (Problem 51). Is the union of two disjoint closed shore sets
a shore set? See [S14] for a counterexample even in the plane. -/
@[category research solved, question, AMS 54]
theorem problem_763 :
    ¬ ∀ (X : Type) (_ : MetricSpace X), Dendroid X →
      ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
        IsShore A → IsShore B → IsShore (A ∪ B) := by
  sorry

end OpenProblemsInTopologyII.Chapter35
