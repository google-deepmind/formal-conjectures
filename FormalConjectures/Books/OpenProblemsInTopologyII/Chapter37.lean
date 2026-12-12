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
# Thirty open problems in the theory of homogeneous continua

*Reference:* J. R. Prajs, *Thirty open problems in the theory of homogeneous continua*, in
E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007, Chapter 37, pp. 345–355.

Curves are one-dimensional metric continua. In the hyperspace of subcontinua we
use the Vietoris topology, which agrees here with the Hausdorff metric topology.

* [B48] R. H. Bing, *A homogeneous indecomposable plane continuum*,
  Duke Math. J. 15 (1948), 729–742.
* [P16] J. R. Prajs, *Uniformly path connected homogeneous continua*,
  Topology Proceedings 48 (2016), 299–308.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter37

open ContinuumTheory TopologicalSpace Topology Set

/-- A compact connected metrizable space with a transitive homeomorphism group. -/
def HomogeneousContinuum (X : Type*) [TopologicalSpace X] : Prop :=
  MetricContinuum X ∧ HomogeneousSpace X

/-- Uniform path connectedness via a compact family of paths. -/
def UniformlyPathConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ P : Set C(unitInterval, X), IsCompact P ∧ ∀ x y : X, ∃ γ ∈ P, γ 0 = x ∧ γ 1 = y

/-- The cubical construction in dimension $d$, keeping the small closed cubes that
meet the $n$-skeleton of their parent at each stage. At most $n$ coordinates can be
strictly in a middle third at any given scale. This gives the Sierpiński carpet for
$(d,n) = (2,1)$ and the universal Menger compactum for $d = 2n+1$. -/
def triadicSet (d n : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, x i ∈ Icc 0 1) ∧ ∀ j : ℕ,
    {i | ∃ k : ℕ, x i * 3 ^ j ∈ Ioo ((k : ℝ) + 1 / 3) ((k : ℝ) + 2 / 3)}.encard ≤ n}

/-- A local chart into the model space at each point. The spaces considered here
are all metrizable and second countable. -/
def ModeledOn (M X : Type*) [TopologicalSpace M] [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : U → M, IsOpenEmbedding f

/-- The generating identifications on the carpet in the definition on p. 347.
The unbounded complementary domain participates as well. -/
def carpetPair (a b : triadicSet 2 1) : Prop :=
  (∃ i, a.val i = b.val i) ∧ ∃ p ∈ (triadicSet 2 1)ᶜ,
    a.val ∈ frontier (connectedComponentIn (triadicSet 2 1)ᶜ p) ∧
    b.val ∈ frontier (connectedComponentIn (triadicSet 2 1)ᶜ p)

/-- The Pontryagin sphere as a quotient of the carpet. A continuous surjection
from the compact carpet to a Hausdorff space is a quotient map. -/
def IsPontryaginSphere (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : triadicSet 2 1 → X, Continuous f ∧ Function.Surjective f ∧
    ∀ a b, f a = f b ↔ Relation.EqvGen carpetPair a b

/-- Problem 788 (Question 1). Is a locally connected two-dimensional homogeneous
continuum in three-space a surface or a Pontryagin sphere? -/
@[category research open, question, AMS 54]
theorem problem_788 :
    ∀ A : Set (ℝ × ℝ × ℝ), HomogeneousContinuum A → LocallyConnectedSpace A →
      HasLebesgueCoveringDimensionEq A 2 → ModeledOn (ℝ × ℝ) A ∨ IsPontryaginSphere A := by
  sorry

/-- Problem 789 (Question 2). Is a nondegenerate simply connected homogeneous continuum
in three-space homeomorphic to the two-sphere? -/
@[category research open, question, AMS 54]
theorem problem_789 :
    ∀ A : Set (ℝ × ℝ × ℝ), HomogeneousContinuum A → Nontrivial A → SimplyConnectedSpace A →
      Nonempty (A ≃ₜ {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}) := by
  sorry

/-- Problem 790 (Question 3). Does simple connectedness imply local connectedness? -/
@[category research open, question, AMS 54]
theorem problem_790 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → SimplyConnectedSpace X →
      LocallyConnectedSpace X := by
  sorry

/-- Problem 791 (Question 4). Is every path-connected homogeneous continuum uniformly
path connected? Prajs proved this in [P16]. -/
@[category research solved, question, AMS 54]
theorem problem_791 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → PathConnectedSpace X →
      UniformlyPathConnected X := by
  sorry

/-- Problem 792 (Question 5). Is every path-connected homogeneous continuum weakly
chainable? See [P16, p. 299] for the affirmative answer. -/
@[category research solved, question, AMS 54]
theorem problem_792 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → PathConnectedSpace X →
      WeaklyChainable X := by
  sorry

/-- An open surjection onto a locally connected continuum along which every path
lifts uniquely once a point over its initial point has been specified. -/
def HasPathLiftingQuotient (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (f : X → Y),
    MetricContinuum Y ∧ LocallyConnectedSpace Y ∧ Continuous f ∧ IsOpenMap f ∧
    Function.Surjective f ∧ ∀ (γ : C(unitInterval, Y)) (x : X), f x = γ 0 →
      ∃! g : C(unitInterval, X), g 0 = x ∧ ∀ t, f (g t) = γ t

/-- Problem 793 (Question 6). Is there an open surjection with unique path lifting
onto a locally connected continuum? -/
@[category research open, question, AMS 54]
theorem problem_793 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → PathConnectedSpace X →
      HasPathLiftingQuotient X := by
  sorry

/-- Problem 793 (Question 6), restricted to curves. -/
@[category research open, question, AMS 54]
theorem problem_793_curve :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      HasLebesgueCoveringDimensionEq X 1 → PathConnectedSpace X → HasPathLiftingQuotient X := by
  sorry

/-- Problem 794 (Question 7). Is a homogeneous curve containing an arc confluently
graph-like? The fibers of each map are compact, so their diameters are attained. -/
@[category research open, question, AMS 54]
theorem problem_794 :
    ∀ (X : Type) (_ : MetricSpace X), HomogeneousContinuum X →
      HasLebesgueCoveringDimensionEq X 1 → (∃ A : Set X, IsArc A) →
      ∀ ε : ℝ, 0 < ε → ∃ (Y : Type) (_ : TopologicalSpace Y) (f : X → Y),
        MetricContinuum Y ∧ (Subsingleton Y ∨ IsFiniteGraph Y) ∧ Continuous f ∧
        Function.Surjective f ∧ Confluent f ∧
        ∀ x y : X, f x = f y → dist x y < ε := by
  sorry

/-- A representation by an inverse sequence of continua satisfying $P$, with
covering bonding maps. The limit carries the subspace topology from the product. -/
def CoveringLimit (X : Type) [TopologicalSpace X] (P : ∀ Y : Type, TopologicalSpace Y → Prop) :
    Prop :=
  ∃ (Y : ℕ → Type) (t : ∀ n, TopologicalSpace (Y n)) (f : ∀ n, Y (n + 1) → Y n),
    (∀ n, MetricContinuum (Y n) ∧ P (Y n) (t n) ∧ IsCoveringMap (f n)) ∧
    Nonempty (X ≃ₜ {y : ∀ n, Y n // ∀ n, f n (y (n + 1)) = y n})

/-- Problem 795 (Question 8, J. H. Case). Must a homogeneous curve containing an arc
be an inverse limit of circles or of Menger curves with covering bonding maps? -/
@[category research open, question, AMS 54]
theorem problem_795 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      HasLebesgueCoveringDimensionEq X 1 → (∃ A : Set X, IsArc A) →
        CoveringLimit X (fun Y _ => IsSimpleClosedCurve Y) ∨
          CoveringLimit X (fun Y _ => Nonempty (Y ≃ₜ triadicSet 3 1)) := by
  sorry

/-- Each point has a neighborhood whose components are manifolds modeled on $M$. -/
def ManifoldComponents (M X : Type*) [TopologicalSpace M] [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, x ∈ interior U ∧ ∀ y ∈ U, ModeledOn M (connectedComponentIn U y)

/-- Problem 796 (Question 9). Do neighborhoods with $n$-manifold components imply
a representation as an inverse limit of $n$-manifolds with covering bonding maps? -/
@[category research open, question, AMS 54]
theorem problem_796 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ n : ℕ, ManifoldComponents (Fin n → ℝ) X →
        CoveringLimit X (fun Y _ => ModeledOn (Fin n → ℝ) Y) := by
  sorry

/-- Problem 796 (Question 9), with $n$-dimensional Menger manifolds. -/
@[category research open, question, AMS 54]
theorem problem_796_menger :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ n : ℕ, ManifoldComponents (triadicSet (2 * n + 1) n) X →
        CoveringLimit X (fun Y _ => ModeledOn (triadicSet (2 * n + 1) n) Y) := by
  sorry

/-- Problem 796 (Question 9), with Hilbert cube manifolds. -/
@[category research open, question, AMS 54]
theorem problem_796_hilbertCube :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ManifoldComponents (ℕ → unitInterval) X →
        CoveringLimit X (fun Y _ => ModeledOn (ℕ → unitInterval) Y) := by
  sorry

/-- Problem 797 (Question 10). Must there be a nondegenerate weakly chainable
subcontinuum? -/
@[category research open, question, AMS 54]
theorem problem_797 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → Nontrivial X →
      ∃ A : Set X, IsSubcontinuum A ∧ Nontrivial A ∧ WeaklyChainable A := by
  sorry

/-- Problem 797 (Question 10), restricted to curves. -/
@[category research open, question, AMS 54]
theorem problem_797_curve :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      HasLebesgueCoveringDimensionEq X 1 →
      ∃ A : Set X, IsSubcontinuum A ∧ Nontrivial A ∧ WeaklyChainable A := by
  sorry

/-- Problem 798 (Question 11). Must there be an arc or a nondegenerate
indecomposable subcontinuum? -/
@[category research open, question, AMS 54]
theorem problem_798 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → Nontrivial X →
      (∃ A : Set X, IsArc A) ∨ ∃ A : Set X, IsSubcontinuum A ∧ Nontrivial A ∧ Indecomposable A := by
  sorry

/-- Problem 798 (Question 11), asking for hereditary indecomposability. -/
@[category research open, question, AMS 54]
theorem problem_798_hereditary :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → Nontrivial X →
      (∃ A : Set X, IsArc A) ∨
        ∃ A : Set X, IsSubcontinuum A ∧ Nontrivial A ∧ HereditarilyIndecomposable A := by
  sorry

/-- Problem 799 (Question 12). Does every homogeneous curve contain an arc or a proper
nondegenerate terminal subcontinuum? -/
@[category research open, question, AMS 54]
theorem problem_799 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      HasLebesgueCoveringDimensionEq X 1 → (∃ A : Set X, IsArc A) ∨
      ∃ A : Set X, IsSubcontinuum A ∧ Nontrivial A ∧ A ≠ univ ∧
        ∀ B : Set X, IsSubcontinuum B → (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A := by
  sorry

/-- Problem 800 (Question 13). Does a finite cover by indecomposable subcontinua
force indecomposability? -/
@[category research open, question, AMS 54]
theorem problem_800 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ F : Set (Set X), F.Finite → ⋃₀ F = univ →
        (∀ A ∈ F, IsSubcontinuum A ∧ Indecomposable A) → Indecomposable X := by
  sorry

/-- Problem 800 (Question 13), with a countable cover. -/
@[category research open, question, AMS 54]
theorem problem_800_countable :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ F : Set (Set X), F.Countable → ⋃₀ F = univ →
        (∀ A ∈ F, IsSubcontinuum A ∧ Indecomposable A) → Indecomposable X := by
  sorry

variable {X : Type*} [TopologicalSpace X]

/-- Two points lie in a connected union of finitely many members of a given family. -/
def LinkedBy (F : Set (Set X)) (x y : X) : Prop :=
  ∃ G ⊆ F, G.Finite ∧ IsConnected (⋃₀ G) ∧ x ∈ ⋃₀ G ∧ y ∈ ⋃₀ G

/-- The equivalence relation defining the $K$-components on p. 349. -/
def SameComponent (K : Set X) (x y : X) : Prop :=
  x = y ∨ LinkedBy {A | ∃ h : X ≃ₜ X, h '' K = A} x y

/-- $κ(X) = 1$ for a continuum means there is a nondegenerate subcontinuum and
all such subcontinua induce the same equivalence relation. -/
def KappaOne (X : Type*) [TopologicalSpace X] : Prop :=
  Nontrivial X ∧ ∀ K L : Set X, IsSubcontinuum K → Nontrivial K → IsSubcontinuum L →
    Nontrivial L → SameComponent K = SameComponent L

/-- Problem 801 (Question 14). Does $κ(X) = 1$ imply path connectedness? -/
@[category research open, question, AMS 54]
theorem problem_801 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → KappaOne X →
      PathConnectedSpace X := by
  sorry

/-- Problem 802 (Question 14). Does $κ(X) = 1$ imply local connectedness? -/
@[category research open, question, AMS 54]
theorem problem_802 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → KappaOne X →
      LocallyConnectedSpace X := by
  sorry

/-! ## Filament and ample subcontinua -/

/-- A filament subcontinuum as in Section 3(i). In some open neighborhood, the
component containing the subcontinuum has empty interior in $X$. -/
def Filament (F : Set X) : Prop :=
  IsSubcontinuum F ∧ ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧
    ∃ x ∈ F, interior (connectedComponentIn U x) = ∅

/-- Every subcontinuum in the complement is filament in the ambient space. -/
def CoFilament (A : Set X) : Prop :=
  ∀ F ⊆ Aᶜ, IsSubcontinuum F → Filament F

/-- A subcontinuum in the closure of the family of filament subcontinua. -/
def AlmostFilament (F : Set X) : Prop :=
  letI := TopologicalSpace.vietoris X
  IsSubcontinuum F ∧ F ∈ closure {K : Set X | Filament K}

/-- A subcontinuum having arbitrarily small neighborhoods that are subcontinua. -/
def Ample (A : Set X) : Prop :=
  IsSubcontinuum A ∧ ∀ U : Set X, IsOpen U → A ⊆ U →
    ∃ B : Set X, IsSubcontinuum B ∧ A ⊆ interior B ∧ B ⊆ U

/-- An inclusion-minimal ample subcontinuum. -/
def MinimalAmple (A : Set X) : Prop :=
  Ample A ∧ ∀ B ⊆ A, Ample B → B = A

/-- The union of all filament subcontinua containing the given point. -/
def filamentComposant (x : X) : Set X :=
  {y | ∃ F : Set X, Filament F ∧ x ∈ F ∧ y ∈ F}

/-- The union of two intersecting filament subcontinua is filament. -/
def FilamentAdditive (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, Filament A → Filament B → (A ∩ B).Nonempty → Filament (A ∪ B)

/-- A singleton or a space with a filament subcontinuum whose complement is a filament set. -/
def Filamentable (X : Type*) [TopologicalSpace X] : Prop :=
  Subsingleton X ∨ ∃ A : Set X, Filament A ∧ CoFilament A

/-- Problem 803 (Question 15). Is every homogeneous continuum filament additive
or filament connected? -/
@[category research open, question, AMS 54]
theorem problem_803 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      FilamentAdditive X ∨ ∀ x y : X, LinkedBy {F : Set X | Filament F} x y := by
  sorry

/-- Problem 804 (Question 16). Is being almost filament inherited by subcontinua? -/
@[category research open, question, AMS 54]
theorem problem_804 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ K L : Set X, IsSubcontinuum K → K ⊆ L → AlmostFilament L → AlmostFilament K := by
  sorry

/-- Problem 805 (Question 17). Do dense filament composants imply that the entire
space is almost filament? -/
@[category research open, question, AMS 54]
theorem problem_805 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      (∀ x : X, Dense (filamentComposant x)) → AlmostFilament (univ : Set X) := by
  sorry

/-- Problem 806 (Question 18). Is each filament composant meagre in its own closure? -/
@[category research open, question, AMS 54]
theorem problem_806 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ x : X,
        IsMeagre (Subtype.val ⁻¹' filamentComposant x : Set (closure (filamentComposant x))) := by
  sorry

/-- Problem 807 (Question 19). In the absence of local connectedness, is there a
nondegenerate subcontinuum whose union with each filament subcontinuum it meets is filament? -/
@[category research open, question, AMS 54]
theorem problem_807 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → ¬ LocallyConnectedSpace X →
      ∃ K : Set X, IsSubcontinuum K ∧ Nontrivial K ∧
        ∀ F : Set X, Filament F → (K ∩ F).Nonempty → Filament (K ∪ F) := by
  sorry

/-- Problem 808 (Question 20). Must at least one projection of a filament subcontinuum
of a product be almost filament? -/
@[category research open, question, AMS 54]
theorem problem_808 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      HomogeneousContinuum X → HomogeneousContinuum Y → ∀ F : Set (X × Y), Filament F →
        AlmostFilament (Prod.fst '' F) ∨ AlmostFilament (Prod.snd '' F) := by
  sorry

/-- Problem 809 (Question 21). Is the product of two nonfilamentable homogeneous
continua nonfilamentable? -/
@[category research open, question, AMS 54]
theorem problem_809 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      HomogeneousContinuum X → HomogeneousContinuum Y →
        ¬ Filamentable X → ¬ Filamentable Y → ¬ Filamentable (X × Y) := by
  sorry

/-- Problem 810 (Question 22). Does a minimal ample subcontinuum with nonempty interior
force indecomposability? -/
@[category research open, question, AMS 54]
theorem problem_810 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ A : Set X, MinimalAmple A → (interior A).Nonempty → Indecomposable X := by
  sorry

/-- Problem 811 (Question 23). Does a finite co-filament set force indecomposability? -/
@[category research open, question, AMS 54]
theorem problem_811 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ C : Set X, CoFilament C → C.Finite → Indecomposable X := by
  sorry

/-- Problem 811 (Question 23), when the co-filament set has at most two points. -/
@[category research open, question, AMS 54]
theorem problem_811_two :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ C : Set X, CoFilament C → C.encard ≤ 2 → Indecomposable X := by
  sorry

/-- Problem 812 (Question 24). Is every indecomposable subcontinuum with nonempty
interior minimal ample? -/
@[category research open, question, AMS 54]
theorem problem_812 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ A : Set X, IsSubcontinuum A → Indecomposable A → (interior A).Nonempty →
        MinimalAmple A := by
  sorry

/-- Problem 813 (Question 25). If all closed co-filament sets are infinite,
do all minimal ample subcontinua have empty interior? -/
@[category research open, question, AMS 54]
theorem problem_813 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      (∀ C : Set X, IsClosed C → CoFilament C → C.Infinite) →
        ∀ A : Set X, MinimalAmple A → interior A = ∅ := by
  sorry

/-- Problem 814 (Question 26). Does indecomposability of every minimal ample subcontinuum
imply filament additivity? -/
@[category research open, question, AMS 54]
theorem problem_814 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      (∀ A : Set X, MinimalAmple A → Indecomposable A) → FilamentAdditive X := by
  sorry

/-- The identity on the hyperspace of subcontinua deforms to a retraction onto the
ample subcontinua. Only the endpoint retraction is required to fix each ample set. -/
def AmpleDeformationRetract (X : Type*) [TopologicalSpace X] : Prop :=
  letI := TopologicalSpace.vietoris X
  ∃ H : unitInterval × Continua X → Continua X, Continuous H ∧
    ∀ A, H (0, A) = A ∧ Ample (H (1, A)).val ∧ (Ample A.val → H (1, A) = A)

/-- Problem 815 (Question 27). Is the space of ample subcontinua a deformation retract
of the full hyperspace of subcontinua? -/
@[category research open, question, AMS 54]
theorem problem_815 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      AmpleDeformationRetract X := by
  sorry

/-- The minimal ample subcontinua form a closed subset of the hyperspace. -/
def MinimalAmpleClosed (X : Type*) [TopologicalSpace X] : Prop :=
  letI := TopologicalSpace.vietoris X
  IsClosed {A : Continua X | MinimalAmple A.val}

/-- The element of the Jones aposyndetic decomposition containing $x$ in a homogeneous
continuum. See J. R. Prajs, *Mutually aposyndetic decomposition of homogeneous continua*,
Canad. J. Math. 62 (2010), p. 184. -/
def jonesElement (x : X) : Set X :=
  {y | ∀ A : Set X, IsSubcontinuum A → x ∈ interior A → y ∈ A}

/-- Problem 816 (Question 28). If the family of minimal ample subcontinua is closed,
does it partition the space? -/
@[category research open, question, AMS 54]
theorem problem_816 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → MinimalAmpleClosed X →
      ∀ x : X, ∃! A : Set X, MinimalAmple A ∧ x ∈ A := by
  sorry

/-- Problem 817 (Question 28). Under the same assumption, is the family of minimal
ample subcontinua the Jones aposyndetic decomposition? -/
@[category research open, question, AMS 54]
theorem problem_817 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → MinimalAmpleClosed X →
      ∀ A : Set X, MinimalAmple A ↔ ∃ x : X, jonesElement x = A := by
  sorry

/-- Problem 818 (Question 28). Does closedness imply membership in Class IV?
As printed this fails for a nondegenerate homogeneous indecomposable continuum such as
the pseudo-arc [B48]. By Proposition 3.2, the whole space is the unique ample
subcontinuum, so the family of minimal ample subcontinua is closed in the metrizable
hyperspace, whereas every singleton is co-filament. -/
@[category research solved, question, AMS 54]
theorem problem_818 :
    ¬ ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → MinimalAmpleClosed X →
      ∀ A : Set X, IsSubcontinuum A → CoFilament A → A = univ := by
  sorry

/-- Problem 819 (Question 29). Does an ample locally connected subcontinuum imply
path connectedness of the whole space? -/
@[category research open, question, AMS 54]
theorem problem_819 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ A : Set X, Ample A → LocallyConnectedSpace A → PathConnectedSpace X := by
  sorry

/-- Problem 819 (Question 29), assuming the ample subcontinuum is path connected. -/
@[category research open, question, AMS 54]
theorem problem_819_pathConnected :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X →
      ∀ A : Set X, Ample A → PathConnectedSpace A → PathConnectedSpace X := by
  sorry

/-- Each point has an open neighborhood whose component at that point is locally
connected there. The connected neighborhoods are relative to the component. -/
def MicroLocallyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ V : Set X, IsOpen V → x ∈ V → ∃ W A : Set X, IsOpen W ∧ x ∈ W ∧ IsConnected A ∧
      W ∩ connectedComponentIn U x ⊆ A ∧ A ⊆ V ∩ connectedComponentIn U x

/-- Problem 820 (Question 30). Is every micro-locally connected homogeneous continuum
an inverse limit of locally connected continua with covering bonding maps? -/
@[category research open, question, AMS 54]
theorem problem_820 :
    ∀ (X : Type) (_ : TopologicalSpace X), HomogeneousContinuum X → MicroLocallyConnected X →
      CoveringLimit X (fun Y _ => LocallyConnectedSpace Y) := by
  sorry

end OpenProblemsInTopologyII.Chapter37
