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
# Indecomposable continua

*Reference:* W. Lewis, *Indecomposable continua*, in E. Pearl (ed.),
*Open Problems in Topology II*, Elsevier, 2007, Chapter 34, pp. 303–317.

Lewis uses compact connected metric spaces until the discussion of nonmetrizable
Hausdorff continua in Question 36 and following.

* [P07] E. Pol, *An $m$-dimensional hereditarily indecomposable continuum with
  exactly $n$ continuous mappings onto itself*, Topology Proc. 31 (2007), 243–256.
* [H11] L. C. Hoehn, *A non-chainable plane continuum with span zero*,
  Fund. Math. 211 (2011), 149–174.
* [HO16] L. C. Hoehn and L. G. Oversteegen, *A complete classification of homogeneous
  plane continua*, Acta Math. 216 (2016), 177–216. https://arxiv.org/abs/1409.6324
* [I17] A. Illanes, *Hereditarily non-weakly chainable continua in products of plane
  continua*, Fund. Math. 239 (2017), 19–27. https://doi.org/10.4064/fm315-10-2016
* [HM25] L. C. Hoehn and H. A. Maldonado-Garcia, *Combinatorial $n$-od covers of graphs*,
  https://arxiv.org/abs/2506.11979
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter34

open ContinuumTheory TopologicalSpace Set Topology
open scoped Cardinal

/-- A hereditarily equivalent continuum is homeomorphic to each nondegenerate subcontinuum. -/
def HereditarilyEquivalent (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsSubcontinuum A → A.Nontrivial → Nonempty (X ≃ₜ A)

/-- Problem 660 (Question 1). Among nondegenerate continua other than the arc,
does hereditary equivalence characterize the pseudo-arc? -/
@[category research open, question, AMS 54]
theorem problem_660 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Nontrivial X →
      ¬ IsArc X → HereditarilyEquivalent X → IsPseudoArc X := by
  sorry

/-- Problem 661 (Question 2). Is every nondegenerate weakly chainable hereditarily
indecomposable continuum a pseudo-arc? -/
@[category research open, question, AMS 54]
theorem problem_661 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Nontrivial X →
      HereditarilyIndecomposable X → WeaklyChainable X → IsPseudoArc X := by
  sorry

/-- Problem 662 (Question 3). Is the pseudo-arc the only nondegenerate homogeneous
nonseparating plane continuum? The classification in [HO16] gives a positive answer. -/
@[category research solved, question, AMS 54]
theorem problem_662 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Nontrivial X →
      HomogeneousSpace X → (∃ f : X → ℝ × ℝ, IsEmbedding f ∧ IsConnected (range f)ᶜ) →
        IsPseudoArc X := by
  sorry

/-- Problem 663 (Question 4). Is every nondegenerate homogeneous tree-like continuum
a pseudo-arc? -/
@[category research open, question, AMS 54]
theorem problem_663 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Nontrivial X →
      HomogeneousSpace X → TreeLike X → IsPseudoArc X := by
  sorry

/-- Problem 664 (Question 5). Is every homogeneous tree-like continuum weakly chainable? -/
@[category research open, question, AMS 54]
theorem problem_664 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HomogeneousSpace X → TreeLike X → WeaklyChainable X := by
  sorry

/-- Problem 665 (Question 6). Do confluent maps preserve chainability? -/
@[category research open, question, AMS 54]
theorem problem_665 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      MetricContinuum X → MetricContinuum Y → Chainable X →
      ∀ f : X → Y, Continuous f → Function.Surjective f → Confluent f → Chainable Y := by
  sorry

/-- A continuum is atriodic if no subcontinuum contains a subcontinuum whose
complement in the former has at least three components. See [HM25, p. 1]. -/
def Atriodic (X : Type*) [TopologicalSpace X] : Prop :=
  ¬ ∃ A B : Set X, IsSubcontinuum A ∧ IsSubcontinuum B ∧ B ⊆ A ∧
    Nonempty (Fin 3 ↪ ConnectedComponents ↥(A \ B))

/-- Problem 666 (Question 7, Mohler). Must a weakly chainable atriodic tree-like
continuum be chainable? Hoehn's span-zero example [H11] gives a negative answer. -/
@[category research solved, question, AMS 54]
theorem problem_666 :
    ¬ ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      WeaklyChainable X → Atriodic X → TreeLike X → Chainable X := by
  sorry

/-- Problem 667 (Question 8, Rogers). Is every nondegenerate homogeneous
indecomposable continuum one-dimensional? -/
@[category research open, question, AMS 54]
theorem problem_667 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Nontrivial X →
      HomogeneousSpace X → Indecomposable X → HasLebesgueCoveringDimensionEq X 1 := by
  sorry

/-- A cell-like compactum embeds in the Hilbert cube so that the embedding is
null-homotopic in every open neighborhood of its image. -/
def CellLike (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ e : X → ℕ → unitInterval, IsEmbedding e ∧
    ∀ U : Set (ℕ → unitInterval), IsOpen U → range e ⊆ U →
      ∃ (p : ℕ → unitInterval) (H : X × unitInterval → ℕ → unitInterval),
        Continuous H ∧ range H ⊆ U ∧ ∀ x, H (x, 0) = e x ∧ H (x, 1) = p

/-- Problem 668 (Question 9, Rogers). Is every homogeneous indecomposable
cell-like continuum tree-like? -/
@[category research open, question, AMS 54]
theorem problem_668 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HomogeneousSpace X → Indecomposable X → CellLike X → TreeLike X := by
  sorry

/-- For a continuous map of compact metric spaces, each nonempty fiber attains
its diameter. Thus these pairwise bounds say that every fiber has diameter below $\varepsilon$. -/
def HasSmallFibers {X : Type*} [MetricSpace X] {Y : Type*} (f : X → Y) (ε : ℝ) : Prop :=
  ∀ x y, f x = f y → dist x y < ε

/-- Problem 669 (Question 10). Is every nondegenerate homogeneous indecomposable
continuum circle-like? -/
@[category research open, question, AMS 54]
theorem problem_669 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Nontrivial X →
      HomogeneousSpace X → Indecomposable X → CircleLike X := by
  sorry

/-- Problem 670 (Question 11). Is every nondegenerate homogeneous plane continuum
circle-like? The classification in [HO16] gives a positive answer. -/
@[category research solved, question, AMS 54]
theorem problem_670 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Nontrivial X →
      HomogeneousSpace X → (∃ f : X → ℝ × ℝ, IsEmbedding f) → CircleLike X := by
  sorry

/-- Problem 671 (Question 12, J. Charatonik). Can a hereditarily indecomposable
continuum be homogeneous under continuous surjections but fail to be homogeneous
under homeomorphisms? -/
@[category research open, question, AMS 54]
theorem problem_671 :
    ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧ HereditarilyIndecomposable X ∧
      ¬ HomogeneousSpace X ∧ ∀ x y : X, ∃ f : X → X,
        Continuous f ∧ Function.Surjective f ∧ f x = y := by
  sorry

/-- Problem 672 (Question 13). Do the arbitrarily small premap fibers obtained
by precomposing each surjection with a suitable homeomorphism characterize the
pseudo-arc among nondegenerate continua? -/
@[category research open, question, AMS 54]
theorem problem_672 :
    ∀ (X : Type) (_ : MetricSpace X), CompactSpace X → ConnectedSpace X → Nontrivial X →
      (∀ ε : ℝ, 0 < ε → ∀ (Y : Type) (_ : TopologicalSpace Y),
        MetricContinuum Y → Nontrivial Y → ∀ f : X → Y, Continuous f →
        Function.Surjective f → ∃ h : X ≃ₜ X, HasSmallFibers (f ∘ h) ε) → IsPseudoArc X := by
  sorry

/-- Problem 673 (Question 14, Lysko). Can taking the product with the pseudo-arc
destroy the fixed point property of a continuum? -/
@[category research open, question, AMS 54]
theorem problem_673 :
    ∃ (X P : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace P),
      MetricContinuum X ∧ HasFPP X ∧ IsPseudoArc P ∧ ¬ HasFPP (X × P) := by
  sorry

/-- Problem 674 (Question 15, Lysko). For every nondegenerate continuum with the
fixed point property, does some nondegenerate continuum with this property
yield a product without it? -/
@[category research open, question, AMS 54]
theorem problem_674 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → Nontrivial X → HasFPP X →
      ∃ (Y : Type) (_ : TopologicalSpace Y), MetricContinuum Y ∧ Nontrivial Y ∧
        HasFPP Y ∧ ¬ HasFPP (X × Y) := by
  sorry

/-- Problem 675 (Question 16, Martin and Nadler). On the pseudo-arc, can every
nonempty closed set be realized as the exact fixed point set of a continuous map? -/
@[category research open, question, AMS 54]
theorem problem_675 :
    ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P →
      ∀ S : Set P, S.Nonempty → IsClosed S → ∃ f : P → P, Continuous f ∧ {x | f x = x} = S := by
  sorry

/-- Problem 675 (Question 16, homeomorphism variant). Can a homeomorphism realize
each such fixed point set? -/
@[category research open, question, AMS 54]
theorem problem_675_homeomorphism :
    ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P →
      ∀ S : Set P, S.Nonempty → IsClosed S → ∃ h : P ≃ₜ P, {x | h x = x} = S := by
  sorry

/-- Problem 676 (Question 17). Must a homeomorphism of a product of hereditarily
indecomposable continua permute the coordinates and act by a homeomorphism
between each factor and the corresponding permuted factor? -/
@[category research open, question, AMS 54]
theorem problem_676 :
    ∀ (ι : Type) (X : ι → Type) (_ : ∀ i, TopologicalSpace (X i)),
      (∀ i, MetricContinuum (X i) ∧ HereditarilyIndecomposable (X i)) →
      ∀ h : (∀ i, X i) ≃ₜ (∀ i, X i), ∃ (σ : Equiv.Perm ι) (g : ∀ i, X i ≃ₜ X (σ i)),
        ∀ x i, h x (σ i) = g i (x i) := by
  sorry

/-- Problem 677 (Question 18, Bellamy). Does every nondegenerate subcontinuum
of a finite power of the pseudo-arc contain a pseudo-arc? Illanes [I17] constructed
a counterexample in the square. -/
@[category research solved, question, AMS 54]
theorem problem_677 :
    ¬ ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P → ∀ n : ℕ,
      ∀ S : Set (Fin n → P), IsSubcontinuum S → S.Nontrivial →
        ∃ T ⊆ S, IsPseudoArc T := by
  sorry

/-- A pseudo-contraction deforms the identity into a constant map using a continuum
as parameter space. -/
def PseudoContractible (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (a b : Y) (p : X) (f : X × Y → X),
    MetricContinuum Y ∧ Continuous f ∧ ∀ x, f (x, a) = x ∧ f (x, b) = p

/-- Problem 678 (Question 19). Is there a nondegenerate indecomposable
pseudo-contractible continuum? -/
@[category research open, question, AMS 54]
theorem problem_678 :
    ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧ Nontrivial X ∧
      Indecomposable X ∧ PseudoContractible X := by
  sorry

/-- Problem 678 (Question 19, hereditary case). Can such a continuum be
hereditarily indecomposable? -/
@[category research open, question, AMS 54]
theorem problem_678_hereditary :
    ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧ Nontrivial X ∧
      HereditarilyIndecomposable X ∧ PseudoContractible X := by
  sorry

/-- Problem 679 (Question 20, Lysko). Identifying the diagonal with the pseudo-arc
itself, must every retraction onto it be a coordinate projection? -/
@[category research open, question, AMS 54]
theorem problem_679 :
    ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P →
      ∀ r : P × P → P, Continuous r → (∀ x, r (x, x) = x) → r = Prod.fst ∨ r = Prod.snd := by
  sorry

/-- Problem 680 (Question 21). Is the homeomorphism group of the pseudo-arc
totally disconnected? For a compact Hausdorff space this group with the compact-open
topology is the subspace of bijections in the space of continuous self-maps. -/
@[category research open, question, AMS 54]
theorem problem_680 :
    ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P →
      TotallyDisconnectedSpace {f : C(P, P) // Function.Bijective f} := by
  sorry

/-- Problem 681 (Question 22). Is there a nondegenerate connected set of continuous
self-maps of the pseudo-arc containing a nonconstant map? -/
@[category research open, question, AMS 54]
theorem problem_681 :
    ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P →
      ∃ S : Set C(P, P), IsConnected S ∧ S.Nontrivial ∧ ∃ f ∈ S, ∃ x y, f x ≠ f y := by
  sorry

/-- The finite upper bounds for the covering dimension of the homeomorphism
group of the pseudo-arc. An empty set encodes infinite dimension. -/
def problem_682.answer : Set ℕ := by
  sorry

/-- Problem 682 (Question 23). What is the covering dimension of the homeomorphism
group of the pseudo-arc? -/
@[category research open, question value, AMS 54]
theorem problem_682 :
    ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P →
      {n | HasLebesgueCoveringDimensionLE {f : C(P, P) // Function.Bijective f} n} =
        problem_682.answer := by
  sorry

/-- Problem 684 (Question 25, Brechner). Does every periodic homeomorphism of
the pseudo-arc admit a square root in its homeomorphism group? -/
@[category research open, question, AMS 54]
theorem problem_684 :
    ∀ (P : Type) (_ : TopologicalSpace P), IsPseudoArc P → ∀ h : P ≃ₜ P,
      (∃ n : ℕ, 0 < n ∧ ∀ x, (⇑h)^[n] x = x) → ∃ g : P ≃ₜ P, ∀ x, g (g x) = h x := by
  sorry

/-- A $G$-like continuum admits continuous surjections onto $G$ with arbitrarily
small fibers. -/
def IsGLike (X : Type*) [MetricSpace X] (G : Type*) [TopologicalSpace G] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : X → G, Continuous f ∧ Function.Surjective f ∧ HasSmallFibers f ε

/-- A simple $n$-od, modeled by the $n$ coordinate segments through the origin
of the unit cube. The case $n=2$ gives an arc. -/
abbrev SimpleOd (n : ℕ) :=
  {x : Fin n → unitInterval // ∀ i j, x i ≠ 0 → x j ≠ 0 → i = j}

/-- The separation between successive levels of the simple $n$-od hierarchy
asked for in Question 26. -/
def SeparatesOds (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ Atriodic X ∧ IsGLike X (SimpleOd (n + 1)) ∧
    ¬ IsGLike X (SimpleOd n)

/-- Problem 685 (Question 26, planar and arc cases). For every $n \ge 2$, can an
atriodic plane continuum be simple $(n+1)$-od-like but not simple $n$-od-like,
with all nondegenerate proper subcontinua arcs? [HM25] gives these examples
for $n \ge 3$ and recalls Ingram's example for $n=2$. -/
@[category research solved, question, AMS 54]
theorem problem_685 :
    ∀ n : ℕ, 2 ≤ n → ∃ (X : Type) (_ : MetricSpace X), SeparatesOds X n ∧
      (∃ f : X → ℝ × ℝ, IsEmbedding f) ∧
      ∀ A : Set X, IsSubcontinuum A → A ≠ univ → A.Nontrivial → IsArc A := by
  sorry

/-- Problem 685 (Question 26, pseudo-arc case). Can every nondegenerate proper
subcontinuum of the example be a pseudo-arc? No planarity assumption is imposed. -/
@[category research open, question, AMS 54]
theorem problem_685_pseudoArc :
    ∀ n : ℕ, 2 ≤ n → ∃ (X : Type) (_ : MetricSpace X), SeparatesOds X n ∧
      ∀ A : Set X, IsSubcontinuum A → A ≠ univ → A.Nontrivial → IsPseudoArc A := by
  sorry

/-- The order on nondegenerate connected graphs in Question 27. A monotone
surjection has connected fibers, which in a finite graph are themselves subgraphs. -/
def IsMonotoneImage (H G : Type*) [TopologicalSpace H] [TopologicalSpace G] : Prop :=
  ∃ f : G → H, Continuous f ∧ Function.Surjective f ∧ ∀ y, IsConnected (f ⁻¹' {y})

/-- Problem 686 (Question 27). For every nondegenerate connected graph $G$, is
there an atriodic $G$-like continuum which fails to be $H$-like for every graph
strictly below $G$ in the monotone image order? See [HM25, p. 1]. -/
@[category research open, question, AMS 54]
theorem problem_686 :
    ∀ (G : Type) (_ : TopologicalSpace G), MetricContinuum G → Nontrivial G → IsFiniteGraph G →
      ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ ConnectedSpace X ∧ Atriodic X ∧
        IsGLike X G ∧ ∀ (H : Type) (_ : TopologicalSpace H), MetricContinuum H →
          Nontrivial H → IsFiniteGraph H → IsMonotoneImage H G → ¬ IsMonotoneImage G H →
            ¬ IsGLike X H := by
  sorry

/-- Problem 688 (Question 29). Can a product of two nondegenerate continua embed
in the Vietoris hyperspace of subcontinua of a hereditarily indecomposable continuum? -/
@[category research open, question, AMS 54]
theorem problem_688 :
    ∃ (X Y Z : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : TopologicalSpace Z),
      MetricContinuum X ∧ HereditarilyIndecomposable X ∧ MetricContinuum Y ∧ Nontrivial Y ∧
        MetricContinuum Z ∧ Nontrivial Z ∧
          letI := TopologicalSpace.vietoris X
          ∃ f : Y × Z → Continua X, IsEmbedding f := by
  sorry

/-- The unit sphere in real coordinate space of dimension $n+1$. -/
abbrev Sphere (n : ℕ) := {x : Fin (n + 1) → ℝ // ∑ i, x i ^ 2 = 1}

/-- Problem 689 (Question 30, Krasinkiewicz). Must a hereditarily indecomposable
continuum of dimension $n \ge 2$ map onto the $n$-sphere by a map that is not
homotopic to a constant? -/
@[category research open, question, AMS 54 55]
theorem problem_689 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → HereditarilyIndecomposable X →
      ∀ n : ℕ, 2 ≤ n → HasLebesgueCoveringDimensionEq X n →
        ∃ f : X → Sphere n, Continuous f ∧ Function.Surjective f ∧
          ¬ ∃ (p : Sphere n) (H : X × unitInterval → Sphere n),
            Continuous H ∧ ∀ x, H (x, 0) = f x ∧ H (x, 1) = p := by
  sorry

/-- The covering dimension is $m$, allowing $m = \infty$ when there is no finite
upper bound. Only nonempty continua are considered here. -/
def HasDimension (X : Type*) [TopologicalSpace X] (m : WithTop ℕ) : Prop :=
  ∀ n : ℕ, HasLebesgueCoveringDimensionLE X n ↔ m ≤ (n : WithTop ℕ)

/-- A realization of a group as the full homeomorphism group of a hereditarily
indecomposable continuum. -/
def RealizesGroup (X : Type) [TopologicalSpace X] (G : Type) [Group G] : Prop :=
  MetricContinuum X ∧ HereditarilyIndecomposable X ∧ Nonempty (G ≃* (X ≃ₜ X))

/-- The group is realizable by some hereditarily indecomposable continuum. -/
def Realizable (G : Type) [Group G] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), RealizesGroup X G

/-- The realizable group laws on a labeled set of size $n$. -/
def problem_693.answer (n : ℕ) : Set (Group (Fin n)) := by
  sorry

/-- Problem 693 (Question 34, first part). Which finite groups occur as the full
homeomorphism group of a hereditarily indecomposable continuum? Every group
of order $n$ can be represented by a group law on `Fin n`. -/
@[category research open, question value, AMS 20 54]
theorem problem_693 :
    ∀ n : ℕ, {g : Group (Fin n) | @Realizable (Fin n) g} = problem_693.answer n := by
  sorry

/-- Every continuous surjection of the space onto itself is a homeomorphism. -/
def OnlyHomeomorphisms (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → X, Continuous f → Function.Surjective f → ∃ h : X ≃ₜ X, ⇑h = f

/-- Problem 693 (Question 34, second part). Can each realizable finite group
be realized so that every continuous self-surjection is a homeomorphism? -/
@[category research open, question, AMS 20 54]
theorem problem_693_surjections :
    ∀ (G : Type) (_ : Group G), Finite G → Realizable G →
      ∃ (X : Type) (_ : TopologicalSpace X), RealizesGroup X G ∧ OnlyHomeomorphisms X := by
  sorry

/-- Problem 693 (Question 34, third part). Can such a realization have any prescribed
positive dimension? Pol [P07] proved this for finite cyclic groups. -/
@[category research open, question, AMS 20 54]
theorem problem_693_dimension :
    ∀ (G : Type) (_ : Group G), Finite G → Realizable G → ∀ m : WithTop ℕ, 0 < m →
      ∃ (X : Type) (_ : TopologicalSpace X), RealizesGroup X G ∧ OnlyHomeomorphisms X ∧
        HasDimension X m := by
  sorry

/-- A Cantor manifold of dimension $m \ge 2$ is a compactum of dimension $m$
in which every closed separator has dimension at least $m-1$. For infinite $m$,
no finite-dimensional closed set may separate the space. -/
def IsCantorManifold (X : Type*) [TopologicalSpace X] (m : WithTop ℕ) : Prop :=
  CompactSpace X ∧ HasDimension X m ∧ ∀ A : Set X, IsClosed A → ¬ IsPreconnected Aᶜ →
    ∀ n : ℕ, HasLebesgueCoveringDimensionLE A n → m ≤ ((n + 1 : ℕ) : WithTop ℕ)

/-- Problem 694 (Question 35). In each dimension $2, 3, \ldots, \infty$, is there a
hereditarily indecomposable Cantor manifold whose only continuous self-surjection
is the identity? -/
@[category research open, question, AMS 54]
theorem problem_694 :
    ∀ m : WithTop ℕ, 2 ≤ m → ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧
      HereditarilyIndecomposable X ∧ IsCantorManifold X m ∧
      ∀ f : X → X, Continuous f → Function.Surjective f → f = id := by
  sorry

/-- A non-metric continuum in the terminology of the last part of Chapter 34. -/
def NonmetricContinuum (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧ ¬ MetrizableSpace X

/-- Problem 695 (Question 36). Can a nonmetrizable hereditarily indecomposable
continuum have just one composant? -/
@[category research open, question, AMS 54]
theorem problem_695 :
    ∃ (X : Type) (_ : TopologicalSpace X), NonmetricContinuum X ∧
      HereditarilyIndecomposable X ∧ #(composants X) = 1 := by
  sorry

/-- Problem 697 (Question 38). If a nonmetrizable indecomposable continuum
has infinitely many composants, must their number be a power of two? -/
@[category research open, question, AMS 3 54]
theorem problem_697 :
    ∀ (X : Type) (_ : TopologicalSpace X), NonmetricContinuum X → Indecomposable X →
      (composants X).Infinite → ∃ κ : Cardinal.{0}, ℵ₀ ≤ κ ∧ #(composants X) = 2 ^ κ := by
  sorry

/-- Problem 698 (Question 39, Smith). Are there nonmetrizable indecomposable
hereditarily equivalent continua other than Smith's example? Since the example
exists, this asks for two distinct homeomorphism types. -/
@[category research open, question, AMS 54]
theorem problem_698 :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NonmetricContinuum X ∧ Indecomposable X ∧ HereditarilyEquivalent X ∧
      NonmetricContinuum Y ∧ Indecomposable Y ∧ HereditarilyEquivalent Y ∧ ¬ Nonempty (X ≃ₜ Y) := by
  sorry

/-- Problem 699 (Question 40, first part, Smith). Is there more than one
homeomorphism type of nonmetrizable homogeneous chainable continuum?
Smith's inverse limit of pseudo-arcs provides one type. -/
@[category research open, question, AMS 54]
theorem problem_699 :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      NonmetricContinuum X ∧ HomogeneousSpace X ∧ Chainable X ∧
      NonmetricContinuum Y ∧ HomogeneousSpace Y ∧ Chainable Y ∧ ¬ Nonempty (X ≃ₜ Y) := by
  sorry

end OpenProblemsInTopologyII.Chapter34
