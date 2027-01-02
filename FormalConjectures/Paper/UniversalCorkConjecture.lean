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
# The universal cork conjecture

*References:*
* [Lad25] R. Ladu, *The Akbulut cork is not universal*, Selecta Math. **31** (2025), 74.
  [arXiv:2311.17028](https://arxiv.org/abs/2311.17028)
* [AY08] S. Akbulut and K. Yasui, *Corks, plugs and exotic structures*,
  J. Gökova Geom. Topol. **2** (2008), 40–82. [arXiv:0806.3010](https://arxiv.org/abs/0806.3010)
* [K3] *K3 problem list*, Problem 4.14,
  https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf
-/

@[expose] public section

open Manifold
open scoped Manifold ContDiff

namespace UniversalCorkConjecture

/-- The boundary of a smooth $4$-manifold modelled on the half-space. -/
abbrev Boundary (C : Type*) [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 4) C] :=
  {x : C // x ∈ (𝓡∂ 4).boundary C}

/-- Insert boundary coordinates of $\mathbb{R}^3$ as the last three coordinates of a point of the
model half-space whose first coordinate is $0$. -/
noncomputable def insertBoundary (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun i => Fin.cases 0 (fun j => v j) i

/-- Drop the first coordinate of a point of $\mathbb{R}^4$. -/
noncomputable def dropBoundary (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => x i.succ

variable {C : Type*} [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 4) C]

/-- The point of $C$ read from boundary coordinates in the preferred chart at `p`. -/
noncomputable def boundaryPointOfChart (p : Boundary C) (v : EuclideanSpace ℝ (Fin 3)) : C :=
  (extChartAt (𝓡∂ 4) p.1).symm (insertBoundary v)

/-- Boundary coordinates on which the preferred chart at `p` is defined and lands on the boundary. -/
noncomputable def boundaryChartSource (p : Boundary C) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | insertBoundary v ∈ (extChartAt (𝓡∂ 4) p.1).target ∧
    boundaryPointOfChart p v ∈ (𝓡∂ 4).boundary C}

/-- The chart representative of a boundary map, written in the fixed source chart at `p` and the
fixed target chart at `f p`. -/
noncomputable def boundaryChartMap (f : Boundary C → Boundary C) (p : Boundary C)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  open scoped Classical in
  if h : boundaryPointOfChart p v ∈ (𝓡∂ 4).boundary C then
    dropBoundary (extChartAt (𝓡∂ 4) (f p).1 (f ⟨boundaryPointOfChart p v, h⟩).1)
  else 0

/-- Boundary coordinates in the source chart at `p` whose images under `f` lie in the source of
the target chart at `f p`. -/
noncomputable def boundaryChartDomain (f : Boundary C → Boundary C) (p : Boundary C) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v ∈ boundaryChartSource p ∧
    ∀ h : boundaryPointOfChart p v ∈ (𝓡∂ 4).boundary C,
      (f ⟨boundaryPointOfChart p v, h⟩).1 ∈ (extChartAt (𝓡∂ 4) (f p).1).source}

/-- A self-map of the boundary is a diffeomorphism if it has a continuous inverse and every chart
representative on the boundary hyperplane is smooth. -/
noncomputable def IsBoundaryDiffeomorph (f : Boundary C → Boundary C) : Prop :=
  ∃ g : Boundary C → Boundary C,
    Continuous f ∧ Continuous g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      ∀ p, ContDiffOn ℝ ∞ (boundaryChartMap f p) (boundaryChartDomain f p) ∧
        ContDiffOn ℝ ∞ (boundaryChartMap g (f p)) (boundaryChartDomain g (f p))

/-- The boundary map extends to a self-homeomorphism of $C$. -/
def ExtendsToHomeomorph (f : Boundary C → Boundary C) : Prop :=
  ∃ h : C ≃ₜ C, ∀ x : Boundary C, h x.1 = (f x).1

/-- The boundary map extends to a self-diffeomorphism of $C$. -/
def ExtendsToDiffeomorph [IsManifold (𝓡∂ 4) ∞ C] (f : Boundary C → Boundary C) : Prop :=
  ∃ Φ : C ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ C, ∀ x : Boundary C, Φ x.1 = (f x).1

/-- A cork is a compact contractible smooth $4$-manifold with nonempty boundary, together with a
boundary involution that is a diffeomorphism, extends to a homeomorphism of the manifold, and does
not extend to a diffeomorphism of the manifold. -/
noncomputable def IsCork [IsManifold (𝓡∂ 4) ∞ C] [CompactSpace C] [T2Space C]
    (f : Boundary C → Boundary C) : Prop :=
  ContractibleSpace C ∧
    ((𝓡∂ 4).boundary C).Nonempty ∧
      IsBoundaryDiffeomorph f ∧
        Function.Involutive f ∧
          ExtendsToHomeomorph f ∧
            ¬ ExtendsToDiffeomorph f

/-- The exterior of a codimension-zero embedding of $C$, namely the complement of the image of the
manifold interior. -/
noncomputable def exterior {X : Type*} (e : C → X) : Set X :=
  (e '' (𝓡∂ 4).interior C)ᶜ

/-- A cork twist of $X$ along an embedding of $C$, reglued by the boundary map $f$.

The exterior of the embedding is diffeomorphic to the exterior of an embedding of $C$ into $Y$,
and the diffeomorphism carries the old boundary point $e(c)$ to the new boundary point of $f(c)$.
-/
noncomputable def IsCorkTwist {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y]
    (f : Boundary C → Boundary C) : Prop :=
  ∃ (e : C → X) (e' : C → Y) (φ : X → Y) (ψ : Y → X),
    IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ e ∧
      IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ e' ∧
        Function.Injective e ∧ Function.Injective e' ∧
          IsOpen (e '' (𝓡∂ 4).interior C) ∧ IsOpen (e' '' (𝓡∂ 4).interior C) ∧
            e '' (𝓡∂ 4).boundary C = frontier (Set.range e) ∧
              e' '' (𝓡∂ 4).boundary C = frontier (Set.range e') ∧
                Set.MapsTo φ (exterior e) (exterior e') ∧
                  Set.MapsTo ψ (exterior e') (exterior e) ∧
                    (∀ x ∈ exterior e, ψ (φ x) = x) ∧
                      (∀ y ∈ exterior e', φ (ψ y) = y) ∧
                        ContinuousOn φ (exterior e) ∧ ContinuousOn ψ (exterior e') ∧
                          ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ (exterior e) ∧
                            ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ (exterior e') ∧
                              ∀ c : Boundary C, φ (e c.1) = e' (f c).1

/-- A cork is universal if every exotic pair of closed simply connected smooth $4$-manifolds is
related by a cork twist of that cork. -/
noncomputable def IsUniversalCork [IsManifold (𝓡∂ 4) ∞ C] [CompactSpace C] [T2Space C]
    (f : Boundary C → Boundary C) : Prop :=
  IsCork f ∧
    ∀ (X Y : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
      [IsManifold (𝓡 4) ∞ X] [CompactSpace X] [T2Space X] [SimplyConnectedSpace X]
      [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y]
      [IsManifold (𝓡 4) ∞ Y] [CompactSpace Y] [T2Space Y] [SimplyConnectedSpace Y],
      Nonempty (X ≃ₜ Y) →
        ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y) →
          IsCorkTwist (X := X) (Y := Y) f

/--
The universal cork conjecture asks whether there is a cork that relates every exotic pair of
closed simply connected smooth $4$-manifolds by a single cork twist.

Every such exotic pair is related by some cork. Ladu proved that the Akbulut cork and the
Akbulut–Yasui corks $W_n$ are not universal, and that no cork is universal for simply connected
$4$-manifolds with connected boundary. Whether a universal cork exists for closed manifolds
remains open. The expected answer is no.
-/
@[category research open, question, AMS 57]
theorem universal_cork_conjecture :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace (EuclideanHalfSpace 4) C)
      (_ : IsManifold (𝓡∂ 4) ∞ C) (_ : CompactSpace C) (_ : T2Space C)
      (f : Boundary C → Boundary C),
      IsUniversalCork f := by
  sorry

/-- The closed unit $4$-ball is contractible. -/
@[category test, AMS 57]
theorem closedBall_four_contractible :
    ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace
    ⟨0, by simp [Metric.mem_closedBall]⟩

/-- The closed unit $4$-ball is compact. -/
@[category test, AMS 57]
theorem closedBall_four_compact :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isCompact_closedBall _ _

/-- The identity is an involution. -/
@[category test, AMS 57]
theorem involutive_id_boundary : Function.Involutive (id : Boundary C → Boundary C) :=
  fun _ => rfl

/-- A contractible space is simply connected. -/
@[category test, AMS 57]
theorem simplyConnected_of_contractible {X : Type*} [TopologicalSpace X] [ContractibleSpace X] :
    SimplyConnectedSpace X :=
  SimplyConnectedSpace.ofContractible X

/-- The identity of the boundary extends to the identity diffeomorphism, so it is not a cork map. -/
@[category test, AMS 57]
theorem id_extendsToDiffeomorph [IsManifold (𝓡∂ 4) ∞ C] :
    ExtendsToDiffeomorph (id : Boundary C → Boundary C) :=
  ⟨Diffeomorph.refl (𝓡∂ 4) C ∞, fun _ => rfl⟩

end UniversalCorkConjecture
