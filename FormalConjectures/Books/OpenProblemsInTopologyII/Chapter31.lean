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
# An update on the elusive fixed-point property

*Reference:* C. L. Hagopian, *An update on the elusive fixed-point property*, in
E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007, Chapter 31, pp. 263–277.

Following p. 263, continua in these questions are nondegenerate. We use the closed
square as a disk. On compact metrizable spaces, asking for arbitrarily small fibers
is equivalent to asking that the fibers refine any prescribed open cover.

* [M12] R. Mańka, *Results and problems in fixed point theory for tree-like continua*,
  Topology Proc. 39 (2012), 113–130.
* [SC17] I. Sadofschi Costa, *Presentation complexes with the fixed point property*,
  Geom. Topol. 21 (2017), 1275–1283.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter31

open ContinuumTheory Set TopologicalSpace Topology

/-- The nonempty faces of a finite simplicial complex of dimension exactly $d$. -/
def IsComplexOfDim {n : ℕ} (K : Finset (Finset (Fin n))) (d : ℕ) : Prop :=
  (∀ s ∈ K, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ K) ∧
    (∀ s ∈ K, s.card ≤ d + 1) ∧ ∃ s ∈ K, s.card = d + 1

/-- The geometric realization in barycentric coordinates. -/
abbrev Realization {n : ℕ} (K : Finset (Finset (Fin n))) :=
  {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ s ∈ K, ∀ i, i ∉ s → x i = 0}

/-- Problem 546 (Bing's Question 1). Does a two-dimensional compact polyhedron with
the fixed-point property and even Euler characteristic exist? Sadofschi Costa proved
that it does [SC17, Corollary 2.7]. Modulo two, the Euler characteristic counts
all nonempty faces. -/
@[category research solved, question, AMS 54 55]
theorem problem_546 :
    ∃ (n : ℕ) (K : Finset (Finset (Fin n))),
      IsComplexOfDim K 2 ∧ HasFPP (Realization K) ∧ Even K.card := by
  sorry

/-- Three copies of the unit interval joined at their common origin. -/
abbrev Triod :=
  {x : Fin 3 → unitInterval // ∀ i j, x i ≠ 0 → x j ≠ 0 → i = j}

/-- A map whose point inverses refine the cover $U$. -/
def SmallFibers {X Y : Type*} (U : Set (Set X)) (f : X → Y) : Prop :=
  ∀ y : Y, ∃ u ∈ U, f ⁻¹' {y} ⊆ u

/-- $X$ is $Y$-like if it admits arbitrarily fine continuous surjections onto $Y$. -/
def Like (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ f : X → Y, Continuous f ∧ Function.Surjective f ∧ SmallFibers U f

/-- Problem 548 (Problem 2). Does every triod-like continuum have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_548 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → Like X Triod → HasFPP X := by
  sorry

/-- The inverse limit of a sequence of triods with bonding maps $f_n$. -/
abbrev TriodLimit (f : ℕ → Triod → Triod) :=
  {x : ℕ → Triod // ∀ n, f n (x (n + 1)) = x n}

/-- Problem 549 (Bing, part a). Does the inverse limit have the fixed-point property
if each bonding map fixes all three endpoints? -/
@[category research open, question, AMS 54]
theorem problem_549 :
    ∀ f : ℕ → Triod → Triod, (∀ n, Continuous (f n)) →
      (∀ n (x : Triod), (∃ i, x.val i = 1) → f n x = x) → HasFPP (TriodLimit f) := by
  sorry

/-- Problem 550 (Bing, part b). What if each bonding map fixes all endpoints and
the branch point? -/
@[category research open, question, AMS 54]
theorem problem_550 :
    ∀ f : ℕ → Triod → Triod, (∀ n, Continuous (f n)) →
      (∀ n (x : Triod), ((∃ i, x.val i = 1) ∨ (∀ i, x.val i = 0)) → f n x = x) →
      HasFPP (TriodLimit f) := by
  sorry

/-- Problem 551 (Bing, part c). Does the inverse limit have the fixed-point property
if each bonding map restricts to the identity on one arm? -/
@[category research open, question, AMS 54]
theorem problem_551 :
    ∀ f : ℕ → Triod → Triod, (∀ n, Continuous (f n)) →
      (∀ n, ∃ i, ∀ x : Triod, (∀ j, j ≠ i → x.val j = 0) → f n x = x) →
      HasFPP (TriodLimit f) := by
  sorry

/-- Each nondegenerate proper subcontinuum of an arc continuum is an arc. -/
def ArcContinuum (X : Type*) [TopologicalSpace X] : Prop :=
  NondegenerateContinuum X ∧ ∀ A : Set X, IsSubcontinuum A → A.Nontrivial → A ≠ univ → IsArc A

/-- Problem 552 (Problem 3). Does every triod-like arc continuum have the
fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_552 :
    ∀ (X : Type) (_ : TopologicalSpace X), ArcContinuum X → Like X Triod → HasFPP X := by
  sorry

/-- Problem 553 (Problem 4). Can two commuting continuous surjections of a triod
onto itself have no coincidence point? -/
@[category research open, question, AMS 54]
theorem problem_553 :
    ∃ f g : Triod → Triod, Continuous f ∧ Continuous g ∧ Function.Surjective f ∧
      Function.Surjective g ∧ Function.Commute f g ∧ ∀ x, f x ≠ g x := by
  sorry

/-- A fan is a dendroid with exactly one ramification point, the common center
of all embedded triods. -/
def Fan (X : Type*) [TopologicalSpace X] : Prop :=
  Dendroid X ∧ ∃! p : X, ∃ e : Triod → X, IsEmbedding e ∧
    ∃ x : Triod, (∀ i, x.val i = 0) ∧ e x = p

/-- In a fan-like continuum, the target fan may depend on the open cover. -/
def FanLike (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (f : X → Y),
      Fan Y ∧ Continuous f ∧ Function.Surjective f ∧ SmallFibers U f

/-- Problem 554 (Problem 5). Does every fan-like continuum have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_554 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → FanLike X → HasFPP X := by
  sorry

/-- Problem 555 (Problem 6, Minc). Does every weakly chainable tree-like arc
continuum have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_555 :
    ∀ (X : Type) (_ : TopologicalSpace X), ArcContinuum X → TreeLike X →
      WeaklyChainable X → HasFPP X := by
  sorry

/-- Problem 556 (Problem 7, Minc). Is there a tree-like arc continuum with a
homeomorphism having no periodic point? -/
@[category research open, question, AMS 37 54]
theorem problem_556 :
    ∃ (X : Type) (_ : TopologicalSpace X), ArcContinuum X ∧ TreeLike X ∧
      ∃ h : X ≃ₜ X, ∀ n : ℕ, 0 < n → ∀ x : X, (h : X → X)^[n] x ≠ x := by
  sorry

/-- An absolute retract in the class of hereditarily unicoherent continua. -/
def IsAbsoluteRetractHU (X : Type*) [TopologicalSpace X] : Prop :=
  NondegenerateContinuum X ∧ HereditarilyUnicoherent X ∧
    ∀ (Y : Type) (_ : TopologicalSpace Y), NondegenerateContinuum Y → HereditarilyUnicoherent Y →
      ∀ e : X → Y, IsEmbedding e → ∃ r : Y → X, Continuous r ∧ Function.LeftInverse r e

/-- Problem 557 (Problem 8, J. J. Charatonik, W. J. Charatonik and Prajs).
Must every absolute retract for hereditarily unicoherent continua be tree-like? -/
@[category research open, question, AMS 54]
theorem problem_557 :
    ∀ (X : Type) (_ : TopologicalSpace X), IsAbsoluteRetractHU X → TreeLike X := by
  sorry

/-- Problem 558 (Problem 9, J. J. Charatonik, W. J. Charatonik and Prajs).
Does every absolute retract for hereditarily unicoherent continua have the
fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_558 :
    ∀ (X : Type) (_ : TopologicalSpace X), IsAbsoluteRetractHU X → HasFPP X := by
  sorry

/-- Problem 559 (Problem 10, Fugate and McLean). Must each pointwise periodic
homeomorphism of a tree-like continuum have a fixed point? -/
@[category research open, question, AMS 37 54]
theorem problem_559 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → TreeLike X → ∀ h : X ≃ₜ X,
      (∀ x, ∃ n : ℕ, 0 < n ∧ (h : X → X)^[n] x = x) → ∃ x, h x = x := by
  sorry

/-- Problem 560 (Problem 11, Bellamy). Does every homogeneous tree-like continuum
have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_560 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → HomogeneousSpace X →
      TreeLike X → HasFPP X := by
  sorry

/-- The Euclidean plane. -/
abbrev Plane := ℝ × ℝ

/-- A closed topological disk. -/
abbrev Disk := unitInterval × unitInterval

/-- A nondegenerate plane continuum. -/
def PlaneContinuum (A : Set Plane) : Prop :=
  IsSubcontinuum A ∧ A.Nontrivial

/-- Problem 561 (Bing's Question 3). Does the intersection of a decreasing
sequence of disks in the plane have the fixed-point property? The intersections
in this question are precisely the nonseparating plane continua and singletons. -/
@[category research open, question, AMS 54]
theorem problem_561 :
    ∀ D : ℕ → Set Plane, Antitone D → (∀ n, Nonempty (D n ≃ₜ Disk)) →
      HasFPP (⋂ n, D n : Set Plane) := by
  sorry

/-- A copy of $X$ in $Y$ admits a retraction whose graph can be approximated
inside every open neighborhood by the graph of a continuous map. -/
def AlmostContinuousRetract (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ (e : X → Y) (r : Y → X), IsEmbedding e ∧ Function.LeftInverse r e ∧
    ∀ G : Set (Y × X), IsOpen G → (∀ y, (y, r y) ∈ G) →
      ∃ f : Y → X, Continuous f ∧ ∀ y, (y, f y) ∈ G

/-- Problem 564 (Problem 14, Garrett). Suppose $Y$ is an almost continuous
retract of a disk and $Z$ is an almost continuous retract of $Y$. Must $Z$
have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_564 :
    ∀ (Y Z : Type) (_ : TopologicalSpace Y) (_ : TopologicalSpace Z),
      NondegenerateContinuum Y → NondegenerateContinuum Z → AlmostContinuousRetract Y Disk →
        AlmostContinuousRetract Z Y → HasFPP Z := by
  sorry

/-- An irreducible continuum in which each indecomposable subcontinuum
has empty interior. -/
def TypeLambda (X : Type*) [TopologicalSpace X] : Prop :=
  NondegenerateContinuum X ∧
    (∃ x y : X, ∀ A : Set X, IsSubcontinuum A → x ∈ A → y ∈ A → A = univ) ∧
    ∀ A : Set X, IsSubcontinuum A → A.Nontrivial → Indecomposable A → interior A = ∅

/-- The tranches are the fibers of the monotone quotient to an arc with
nowhere dense fibers (pp. 267–268). The decomposition is unique. -/
def TrancheMap {X : Type*} [TopologicalSpace X] (q : X → unitInterval) : Prop :=
  Continuous q ∧ Function.Surjective q ∧
    ∀ t, IsConnected (q ⁻¹' {t}) ∧ interior (q ⁻¹' {t}) = ∅

/-- Problem 565 (Problem 15). If each tranche of a type $λ$ plane continuum
is nonseparating and has the fixed-point property, does the continuum have it? -/
@[category research open, question, AMS 54]
theorem problem_565 :
    ∀ A : Set Plane, TypeLambda A → ∀ q : A → unitInterval, TrancheMap q →
      (∀ t, IsConnected (Subtype.val '' (q ⁻¹' {t}))ᶜ ∧ HasFPP (q ⁻¹' {t})) → HasFPP A := by
  sorry

/-- Problem 566 (Problem 16). What if each tranche has the fixed-point property
and the decomposition is continuous, i.e. the quotient map is also open? -/
@[category research open, question, AMS 54]
theorem problem_566 :
    ∀ A : Set Plane, TypeLambda A → ∀ q : A → unitInterval, TrancheMap q →
      IsOpenMap q → (∀ t, HasFPP (q ⁻¹' {t})) → HasFPP A := by
  sorry

/-- Problem 567 (Problem 17). Does each hereditarily indecomposable nonseparating
plane continuum have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_567 :
    ∀ A : Set Plane, PlaneContinuum A → HereditarilyIndecomposable A →
      IsConnected Aᶜ → HasFPP A := by
  sorry

/-- Problem 568 (Problem 18). Does every arcwise connected disk-like continuum
have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_568 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → ArcwiseConnected X →
      Like X Disk → HasFPP X := by
  sorry

/-- Problem 569 (Problem 19). Does every disk-like product of two continua
have the fixed-point property? Both factors are required to be nondegenerate. -/
@[category research open, question, AMS 54]
theorem problem_569 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NondegenerateContinuum X → NondegenerateContinuum Y → Like (X × Y) Disk → HasFPP (X × Y) := by
  sorry

/-- The hyperspace $C(X)$ of nonempty subcontinua, including singletons, admits
arbitrarily fine continuous maps *into* the plane. We use the Vietoris topology. -/
def HyperspaceMapsToPlane (X : Type*) [TopologicalSpace X] : Prop :=
  letI := TopologicalSpace.vietoris X
  ∀ U : Set (Set (Continua X)), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ f : Continua X → Plane, Continuous f ∧ SmallFibers U f

/-- Problem 570 (Problem 20). Can the $δ$-connectedness assumption be dropped in
Theorem 4? If $C(X)$ admits $ε$-maps into the plane for every $ε > 0$, must $X$
be arc-like or circle-like? -/
@[category research open, question, AMS 54]
theorem problem_570 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → HyperspaceMapsToPlane X →
      Like X unitInterval ∨ CircleLike X := by
  sorry

/-- Every self-map homotopic to the identity has a fixed point. -/
def HasDeformationFPP (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ h : unitInterval × X → X, Continuous h → (∀ x, h (0, x) = x) → ∃ x, h (1, x) = x

/-- Problem 571 (Problem 21). Does every disk-like continuum have the
fixed-point property for deformations? -/
@[category research open, question, AMS 54 55]
theorem problem_571 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → Like X Disk →
      HasDeformationFPP X := by
  sorry

/-- Problem 572 (Problem 22). Does every hereditarily decomposable continuum
containing no simple closed curve have the fixed-point property for deformations? -/
@[category research open, question, AMS 54 55]
theorem problem_572 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      HereditarilyDecomposable X →
      (∀ A : Set X, ¬ IsSimpleClosedCurve A) → HasDeformationFPP X := by
  sorry

/-- The minimum dimension found by Sadofschi Costa [SC17]. -/
def problem_573.answer : ℕ := 2

/-- Problem 573 (Bing's Question 8). What is the least dimension of a compact
polyhedron with the fixed-point property that loses it on attaching a disk
along an arc? The answer is two [SC17, Theorem 2.12]. -/
@[category research solved, question value, AMS 54 55]
theorem problem_573 :
    IsLeast {d : ℕ | ∃ (n : ℕ) (K : Finset (Finset (Fin n))) (Z : Type)
        (_ : TopologicalSpace Z) (P D : Set Z), IsComplexOfDim K d ∧ T2Space Z ∧
          Nonempty (P ≃ₜ Realization K) ∧ Nonempty (D ≃ₜ Disk) ∧ IsArc (P ∩ D : Set Z) ∧
          HasFPP P ∧ ¬ HasFPP (P ∪ D : Set Z)} problem_573.answer := by
  sorry

/-- Problem 574 (Problem 23, Mańka). Must the union of two one-dimensional
plane continua with the fixed-point property have that property if their
intersection is nonempty and arcwise connected? -/
@[category research open, question, AMS 54]
theorem problem_574 :
    ∀ A B : Set Plane, PlaneContinuum A → PlaneContinuum B →
      HasLebesgueCoveringDimensionEq A 1 → HasLebesgueCoveringDimensionEq B 1 →
      HasFPP A → HasFPP B → (A ∩ B).Nonempty → ArcwiseConnected (A ∩ B : Set Plane) →
      HasFPP (A ∪ B : Set Plane) := by
  sorry

/-- Problem 575 (Bing's Question 10). If a plane continuum has the fixed-point
property, must its product with an arc have that property? -/
@[category research open, question, AMS 54]
theorem problem_575 :
    ∀ A : Set Plane, PlaneContinuum A → HasFPP A → HasFPP (↥A × unitInterval) := by
  sorry

/-- Problem 576 (Problem 24). Is the fixed-point property preserved by taking
the product of a tree-like continuum with an arc? -/
@[category research open, question, AMS 54]
theorem problem_576 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → TreeLike X → HasFPP X →
      HasFPP (X × unitInterval) := by
  sorry

/-- Problem 577 (Problem 25). Is the fixed-point property preserved by taking
the product of a uniquely arcwise connected continuum with an arc? -/
@[category research open, question, AMS 54]
theorem problem_577 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X → UniquelyArcwiseConnected X →
      HasFPP X → HasFPP (X × unitInterval) := by
  sorry

/-- Problem 578 (Problem 26). Does the product of a uniquely arcwise connected
plane continuum and an arc always have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_578 :
    ∀ A : Set Plane, PlaneContinuum A → UniquelyArcwiseConnected A →
      HasFPP (↥A × unitInterval) := by
  sorry

/-- Problem 579 (Problem 27). Does the product of a simply connected plane
continuum and an arc always have the fixed-point property? -/
@[category research open, question, AMS 54 55]
theorem problem_579 :
    ∀ A : Set Plane, PlaneContinuum A → SimplyConnectedSpace A →
      HasFPP (↥A × unitInterval) := by
  sorry

/-- Problem 580 (Problem 28, Lysko and Mańka). Must each homeomorphism of a
two-dimensional contractible continuum have a fixed point? -/
@[category research open, question, AMS 54 55]
theorem problem_580 :
    ∀ (X : Type) (_ : TopologicalSpace X), NondegenerateContinuum X →
      HasLebesgueCoveringDimensionEq X 2 → ContractibleSpace X → ∀ h : X ≃ₜ X, ∃ x, h x = x := by
  sorry

/-- The topological cone, collapsing the top of the cylinder to a point. -/
abbrev ConeSpace (X : Type*) :=
  Quot (fun x y : X × unitInterval ↦ x = y ∨ (x.2 = 1 ∧ y.2 = 1))

/-- Problem 581 (Problem 29, Bellamy). Must the cone over an arc continuum
have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_581 :
    ∀ (X : Type) (_ : TopologicalSpace X), ArcContinuum X → HasFPP (ConeSpace X) := by
  sorry

/-- Problem 582 (Problem 30, Prajs). Must the cone over a dendroid have the
fixed-point property? Mańka proved this in [M12, Corollary 3.5]. -/
@[category research solved, question, AMS 54]
theorem problem_582 :
    ∀ (X : Type) (_ : TopologicalSpace X), Dendroid X → Nontrivial X → HasFPP (ConeSpace X) := by
  sorry

/-- Problem 583 (Problem 31). Must the cone over a uniquely arcwise connected
plane continuum have the fixed-point property? -/
@[category research open, question, AMS 54]
theorem problem_583 :
    ∀ A : Set Plane, PlaneContinuum A → UniquelyArcwiseConnected A → HasFPP (ConeSpace A) := by
  sorry

/-- Problem 584 (Problem 32). Must the cone over a simply connected plane continuum
have the fixed-point property? -/
@[category research open, question, AMS 54 55]
theorem problem_584 :
    ∀ A : Set Plane, PlaneContinuum A → SimplyConnectedSpace A → HasFPP (ConeSpace A) := by
  sorry

end OpenProblemsInTopologyII.Chapter31
