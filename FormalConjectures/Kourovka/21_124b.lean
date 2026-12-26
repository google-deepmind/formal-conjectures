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
# Conjecture 21.124(b)

by I. Soroko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.124(b).
-/

@[expose] public section

namespace Kourovka.«21.124b»

/-- The right-angled Artin group associated with a simple graph $\Gamma$ on vertex set $V$. -/
abbrev RAAG (V : Type) (Γ : SimpleGraph V) : Type :=
  PresentedGroup
    { w : FreeGroup V |
        ∃ u v : V,
          Γ.Adj u v ∧
          w = FreeGroup.of u * FreeGroup.of v *
            (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ }

/-- A group $G$ is *free-by-cyclic* if it has a finitely generated free normal subgroup $N$
with infinite cyclic quotient $G / N \cong \mathbb{Z}$. -/
def IsFreeByCyclic (G : Type) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal) (k : ℕ),
    Nonempty (N ≃* FreeGroup (Fin k)) ∧
    Nonempty ((G ⧸ N) ≃* Multiplicative ℤ)

/-- A geodesic segment from $x$ to $y$ in a metric space $X$. -/
def IsGeodesicSegment {X : Type} [MetricSpace X] (x y : X)
    (γ : Set.Icc (0 : ℝ) (dist x y) → X) : Prop :=
  Isometry γ ∧
    γ ⟨0, Set.left_mem_Icc.mpr dist_nonneg⟩ = x ∧
    γ ⟨dist x y, Set.right_mem_Icc.mpr dist_nonneg⟩ = y

/-- A metric space is *geodesic* if every pair of points is joined by a geodesic segment. -/
def IsGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Set.Icc (0 : ℝ) (dist x y) → X, IsGeodesicSegment x y γ

/-- The $\mathrm{CAT}(0)$ comparison condition: geodesic triangles in $X$ are no thicker
than their Euclidean comparison triangles in $\mathbb{R}^2$. -/
def IsCAT0 (X : Type) [MetricSpace X] : Prop :=
  ∀ (x y z : X)
    (γxy : Set.Icc (0 : ℝ) (dist x y) → X)
    (γxz : Set.Icc (0 : ℝ) (dist x z) → X),
    IsGeodesicSegment x y γxy →
    IsGeodesicSegment x z γxz →
    ∀ (x' y' z' : EuclideanSpace ℝ (Fin 2)),
      dist x' y' = dist x y →
      dist y' z' = dist y z →
      dist z' x' = dist z x →
      ∀ (s : Set.Icc (0 : ℝ) (dist x y))
        (t : Set.Icc (0 : ℝ) (dist x z))
        (p' q' : EuclideanSpace ℝ (Fin 2)),
        dist x' p' = s.val →
        dist p' y' = dist x y - s.val →
        dist x' q' = t.val →
        dist q' z' = dist x z - t.val →
        dist (γxy s) (γxz t) ≤ dist p' q'

/-- A metric space is *proper* if every closed ball is compact. -/
def IsProperSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ (x : X) (r : ℝ), IsCompact (Metric.closedBall x r)

/-- Properly discontinuous action of $G$ on a metric space $X$. -/
def ProperlyDiscontinuous (G X : Type) [Monoid G] [MetricSpace X] [MulAction G X] : Prop :=
  ∀ K : Set X, IsCompact K →
    Set.Finite { g : G | ((fun x => g • x) '' K ∩ K).Nonempty }

/-- Cocompact action of $G$ on a metric space $X$. -/
def Cocompact (G X : Type) [Monoid G] [MetricSpace X] [MulAction G X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K

/-- A group $G$ is a $\mathrm{CAT}(0)$ group if it acts properly discontinuously and
cocompactly by isometries on a proper geodesic $\mathrm{CAT}(0)$ metric space. -/
def IsCAT0Group (G : Type) [Group G] : Prop :=
  ∃ (X : Type) (_ : Nonempty X) (_ : MetricSpace X),
    IsProperSpace X ∧ IsGeodesic X ∧ IsCAT0 X ∧
    ∃ (_ : MulAction G X),
      (∀ g : G, Isometry (fun x : X => g • x)) ∧
      ProperlyDiscontinuous G X ∧ Cocompact G X

/-- A group $G$ virtually embeds into a right-angled Artin group if some finite-index
subgroup of $G$ embeds into a right-angled Artin group. -/
def VirtuallyEmbedsIntoRAAG (G : Type) [Group G] : Prop :=
  ∃ (H : Subgroup G),
    H.FiniteIndex ∧
    ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)) (φ : H →* RAAG (Fin m) Γ),
      Function.Injective φ

/--
A group $G$ is called a $\mathrm{CAT}(0)$ group if it acts properly discontinuously and
cocompactly by isometries on a $\mathrm{CAT}(0)$ metric space.

(b) Does every $\mathrm{CAT}(0)$ free-by-cyclic group virtually embed into a right-angled
Artin group?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_124b :
    ∀ (G : Type) [Group G],
      IsCAT0Group G → IsFreeByCyclic G → VirtuallyEmbedsIntoRAAG G := by
  sorry

end Kourovka.«21.124b»
