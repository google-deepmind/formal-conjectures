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
# Problem 21.49

by A. Genevois

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.49.
-/

@[expose] public section

namespace Kourovka.«21.49»

/--
A metric space $S$ is *Gromov hyperbolic* if it satisfies the four-point condition: there is
$\delta \geqslant 0$ such that for all $w, x, y, z \in S$,
$$d(w, x) + d(y, z) \leqslant \max\bigl(d(w, y) + d(x, z),\ d(w, z) + d(x, y)\bigr) + 2\delta.$$
-/
def IsGromovHyperbolic (S : Type*) [PseudoMetricSpace S] : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ ∀ w x y z : S,
    dist w x + dist y z ≤ max (dist w y + dist x z) (dist w z + dist x y) + 2 * δ

/--
An action of $G$ on a metric space $S$ is *acylindrical* if for every $\varepsilon > 0$ there exist
$R, N > 0$ such that for all $x, y \in S$ with $d(x, y) \geqslant R$, at most $N$ elements
$g \in G$ satisfy $d(x, gx) \leqslant \varepsilon$ and $d(y, gy) \leqslant \varepsilon$.
-/
def IsAcylindricalAction (G S : Type*) [Group G] [MulAction G S] [PseudoMetricSpace S] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∃ N : ℕ, ∀ x y : S, R ≤ dist x y →
    {g : G | dist x (g • x) ≤ ε ∧ dist y (g • y) ≤ ε}.Finite ∧
      {g : G | dist x (g • x) ≤ ε ∧ dist y (g • y) ≤ ε}.ncard ≤ N

/-- A geodesic segment from $x$ to $y$ in a metric space $S$. -/
def IsGeodesicSegment {S : Type*} [PseudoMetricSpace S] (x y : S)
    (γ : Set.Icc (0 : ℝ) (dist x y) → S) : Prop :=
  Isometry γ ∧
    γ ⟨0, Set.left_mem_Icc.mpr dist_nonneg⟩ = x ∧
    γ ⟨dist x y, Set.right_mem_Icc.mpr dist_nonneg⟩ = y

/-- A metric space is *geodesic* if every pair of points is joined by a geodesic segment. -/
def IsGeodesicSpace (S : Type*) [PseudoMetricSpace S] : Prop :=
  ∀ x y : S, ∃ γ : Set.Icc (0 : ℝ) (dist x y) → S, IsGeodesicSegment x y γ

/-- An action of $G$ on $S$ has *unbounded orbits* if some orbit is unbounded. -/
def HasUnboundedOrbit (G S : Type*) [Group G] [MulAction G S] [PseudoMetricSpace S] : Prop :=
  ∃ x : S, ∀ C : ℝ, ∃ g : G, C < dist x (g • x)

/-- A group is *virtually cyclic* if it has a cyclic subgroup of finite index. -/
def IsVirtuallyCyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsCyclic H

/--
A group $G$ is *acylindrically hyperbolic* if it is not virtually cyclic and admits an action by
isometries on a geodesic Gromov hyperbolic metric space that is acylindrical and has unbounded
orbits. The space is required to be geodesic, as in Osin's definition
([Osin, §2.2](https://arxiv.org/pdf/1304.1246#page=6)): without this requirement, $\mathbb{Z}^2$
acting on itself by translations with the distance $\log(1 + d)$ of the word metric would satisfy
the predicate, although its infinite centre rules out acylindrical hyperbolicity.
-/
def IsAcylindricallyHyperbolic (G : Type*) [Group G] : Prop :=
  ¬ IsVirtuallyCyclic G ∧
    ∃ (S : Type) (_ : PseudoMetricSpace S) (_ : MulAction G S),
      IsGeodesicSpace S ∧ IsGromovHyperbolic S ∧
        (∀ (g : G) (x y : S), dist (g • x) (g • y) = dist x y) ∧
        IsAcylindricalAction G S ∧ HasUnboundedOrbit G S

/--
Is the automorphism group of a finitely generated acylindrically hyperbolic group also
acylindrically hyperbolic?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_49 :
    ∀ (G : Type) (_ : Group G) (_ : Group.FG G),
      IsAcylindricallyHyperbolic G → IsAcylindricallyHyperbolic (MulAut G) := by
  sorry

/-- The trivial group is virtually cyclic. -/
@[category test, AMS 20]
theorem isVirtuallyCyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsVirtuallyCyclic G :=
  ⟨⊤, inferInstance, isCyclic_of_subsingleton⟩

/-- A virtually cyclic group is not acylindrically hyperbolic. -/
@[category test, AMS 20]
theorem not_isAcylindricallyHyperbolic_of_isVirtuallyCyclic (G : Type*) [Group G]
    (h : IsVirtuallyCyclic G) : ¬ IsAcylindricallyHyperbolic G :=
  fun hG => hG.1 h

/-- A cyclic group is virtually cyclic. -/
@[category test, AMS 20]
theorem isVirtuallyCyclic_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    IsVirtuallyCyclic G :=
  ⟨⊤, inferInstance, inferInstance⟩

/-- A cyclic group is not acylindrically hyperbolic. -/
@[category test, AMS 20]
theorem not_isAcylindricallyHyperbolic_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    ¬ IsAcylindricallyHyperbolic G :=
  not_isAcylindricallyHyperbolic_of_isVirtuallyCyclic G (isVirtuallyCyclic_of_isCyclic G)

end Kourovka.«21.49»
