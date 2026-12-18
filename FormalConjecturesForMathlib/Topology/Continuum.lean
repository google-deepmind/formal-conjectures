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

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.UnitInterval

/-!
# Continua and their subcontinua

We use the conventions of Part III of E. Pearl (ed.), *Open Problems in Topology II*,
Elsevier, 2007, in particular Chapters 31–35. We allow a one-point continuum and
state nondegeneracy separately. The covering descriptions of chainability and
tree-likeness use open refinements instead of a choice of compatible metric.
-/

@[expose] public section

namespace ContinuumTheory

open Set Topology TopologicalSpace Filter

variable (X : Type*) [TopologicalSpace X]

/-- A nonempty compact connected metrizable space. -/
def MetricContinuum : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ MetrizableSpace X

/-- A subcontinuum may be a singleton. -/
def IsSubcontinuum {Y : Type*} [TopologicalSpace Y] (s : Set Y) : Prop :=
  IsCompact s ∧ IsConnected s

/-- The family of subcontinua, equipped with the relative Vietoris topology when needed. -/
abbrev Continua := {s : Set X // IsSubcontinuum s}

/-- The fixed-point property for continuous self-maps. -/
def HasFPP : Prop :=
  ∀ f : X → X, Continuous f → ∃ x, f x = x

/-- An arc is a space homeomorphic to the closed unit interval. -/
def IsArc : Prop := Nonempty (X ≃ₜ unitInterval)

/-- A simple closed curve is a space homeomorphic to the circle. -/
def IsSimpleClosedCurve : Prop := Nonempty (X ≃ₜ Circle)

/-- Any two distinct points are joined by an embedded arc. -/
def ArcwiseConnected : Prop :=
  ∀ x y : X, x ≠ y → ∃ f : unitInterval → X, IsEmbedding f ∧ f 0 = x ∧ f 1 = y

/-- The space cannot be written as the union of two proper subcontinua. -/
def Indecomposable : Prop :=
  ¬ ∃ A B : Set X, IsSubcontinuum A ∧ IsSubcontinuum B ∧
    A ≠ univ ∧ B ≠ univ ∧ A ∪ B = univ

/-- Every subcontinuum is indecomposable. -/
def HereditarilyIndecomposable : Prop :=
  ∀ A : Set X, IsSubcontinuum A → Indecomposable A

/-- Intersections of subcontinua are connected when nonempty. -/
def HereditarilyUnicoherent : Prop :=
  ∀ A B : Set X, IsSubcontinuum A → IsSubcontinuum B → IsPreconnected (A ∩ B)

/-- An arcwise connected, hereditarily unicoherent metric continuum. -/
def Dendroid : Prop := MetricContinuum X ∧ ArcwiseConnected X ∧ HereditarilyUnicoherent X

/-- A locally connected dendroid. -/
def Dendrite : Prop := Dendroid X ∧ LocallyConnectedSpace X

/-- Every open cover admits a finite chain refining it. Two links meet precisely
when their indices are equal or consecutive. See Ingram, Chapter 33, p. 289. -/
def Chainable : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ (n : ℕ) (V : Fin n → Set X), (⋃ i, V i) = univ ∧
      (∀ i, IsOpen (V i) ∧ ∃ u ∈ U, V i ⊆ u) ∧
      ∀ i j, (V i ∩ V j).Nonempty ↔ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

/-- Every open cover admits a finite open refinement with a tree as its nerve.
A tree contains no triangle, so the pairwise intersections also exclude all higher faces. -/
def TreeLike : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ (n : ℕ) (V : Fin n → Set X) (G : SimpleGraph (Fin n)), G.IsTree ∧
      (⋃ i, V i) = univ ∧ (∀ i, (V i).Nonempty ∧ IsOpen (V i) ∧ ∃ u ∈ U, V i ⊆ u) ∧
      ∀ i j, G.Adj i j ↔ i ≠ j ∧ (V i ∩ V j).Nonempty

/-- Maps onto the circle with fibers subordinate to any prescribed open cover. -/
def CircleLike : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ f : X → Circle, Continuous f ∧ Function.Surjective f ∧
      ∀ y, ∃ u ∈ U, f ⁻¹' {y} ⊆ u

/-- Bing's characterization of the pseudo-arc as the nondegenerate hereditarily
indecomposable chainable metric continuum. -/
def IsPseudoArc : Prop :=
  MetricContinuum X ∧ Nontrivial X ∧ Chainable X ∧ HereditarilyIndecomposable X

/-- A weakly chainable continuum is a continuous image of the pseudo-arc. -/
def WeaklyChainable : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), IsPseudoArc Y ∧
    ∃ f : Y → X, Continuous f ∧ Function.Surjective f

/-- Every component of the preimage of a subcontinuum maps onto it.
Continuity and surjectivity of the map are stated separately. -/
def Confluent {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : A → B) : Prop :=
  ∀ H : Set B, IsSubcontinuum H → ∀ x : A, f x ∈ H →
    f '' (connectedComponentIn (f ⁻¹' H) x) = H

/-- A nondegenerate metric continuum, as in Chapters 31 and 32. -/
def NondegenerateContinuum (X : Type*) [TopologicalSpace X] : Prop :=
  MetricContinuum X ∧ Nontrivial X

/-- On p. 270 unique arcwise connectivity is expressed by the absence of a
simple closed curve in an arcwise connected continuum. -/
def UniquelyArcwiseConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ArcwiseConnected X ∧ ∀ A : Set X, ¬ IsSimpleClosedCurve A

attribute [local instance] TopologicalSpace.vietoris

/-- A Whitney map on $C(X)$ takes singletons to zero and strictly increases with inclusion. -/
def IsWhitney {X : Type*} [TopologicalSpace X] (μ : Continua X → ℝ) : Prop :=
  Continuous μ ∧ (∀ A, 0 ≤ μ A) ∧ (∀ A : Continua X, ∀ x, A.val = {x} → μ A = 0) ∧
    ∀ A B : Continua X, A.val ⊂ B.val → μ A < μ B

/-- The hyperspace $2^X$ of all nonempty closed subsets. -/
abbrev Hyperspace (X : Type*) [TopologicalSpace X] :=
  {A : Set X // A.Nonempty ∧ IsClosed A}

/-- The distinct composants of a continuum. The composant of a point is the
union of all proper subcontinua through the point. -/
def composants (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  range fun x : X ↦ {y : X | ∃ A : Set X, IsSubcontinuum A ∧ A ≠ univ ∧ x ∈ A ∧ y ∈ A}

/-- Endpoints are never interior points of an embedded interval. -/
def endpoints (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ∀ f : unitInterval → X, IsEmbedding f → ∀ t, f t = x → t = 0 ∨ t = 1}

/-- The property of Kelley, expressed by convergent sequences of subcontinua. -/
def HasKelley (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (u : ℕ → X), Tendsto u atTop (𝓝 x) →
    ∀ A : Set X, IsSubcontinuum A → x ∈ A → ∃ K : ℕ → Set X,
      (∀ n, IsSubcontinuum (K n) ∧ u n ∈ K n) ∧ Tendsto K atTop (𝓝 A)

/-- A continuum is a finite graph if it is covered by finitely many arcs with
pairwise finite intersections.
Subdividing at the intersection points gives edges meeting only at endpoints. -/
def IsFiniteGraph (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ F : Set (Set X), F.Finite ∧ ⋃₀ F = univ ∧ (∀ A ∈ F, IsArc A) ∧
    F.Pairwise (fun A B ↦ (A ∩ B).Finite)

/-- Every nondegenerate subcontinuum is decomposable. -/
def HereditarilyDecomposable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsSubcontinuum A → A.Nontrivial → ¬ Indecomposable A

/-- Singleton sets are subcontinua, including in spaces with no separation assumptions. -/
theorem isSubcontinuum_singleton (x : X) : IsSubcontinuum ({x} : Set X) :=
  ⟨isCompact_singleton, isConnected_singleton⟩

/-- A one-point space cannot be decomposed into two proper subcontinua. -/
theorem indecomposable_of_subsingleton [Subsingleton X] : Indecomposable X := by
  rintro ⟨A, B, hA, _, hne, _, _⟩
  obtain ⟨x, hx⟩ := hA.2.nonempty
  exact hne (eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx)

end ContinuumTheory
