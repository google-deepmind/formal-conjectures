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
# Half-homogeneous continua

*Reference:* S. B. Nadler, Jr., *$1/2$-Homogeneous continua*, in E. Pearl (ed.),
*Open Problems in Topology II*, Elsevier, 2007, Chapter 36, pp. 335–344.

A continuum is a nonempty compact connected metric space. The hyperspace $C(X)$
of its subcontinua carries the Vietoris topology, which agrees with the topology
of the Hausdorff metric.

* [PV13] P. Pyrih and B. Vejnar, *Half-homogeneous indecomposable circle-like
  continuum*, Topology Appl. 160 (2013), 56–58.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter36

open Set Topology TopologicalSpace ContinuumTheory

/-- The action of the self-homeomorphisms of $X$ has exactly two orbits, represented
by $a$ and $b$. -/
def HalfHomogeneous (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ a b : X, (¬ ∃ h : X ≃ₜ X, h a = b) ∧ ∀ x : X, ∃ h : X ≃ₜ X, h a = x ∨ h b = x

/-- The circles of radius $1/n$ centered at $(1/n,0)$, for $n = 1, 2, \ldots$,
with the subspace topology from the plane. -/
abbrev HawaiianEarring :=
  {p : ℝ × ℝ // ∃ n : ℕ, (p.1 - 1 / ((n : ℝ) + 1)) ^ 2 + p.2 ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2}

/-- Problem 768 (Problem 3.12). Is there a half-homogeneous indecomposable
arc-like continuum? For the equivalence with chainability and the question,
see [PV13, §1 and Problem 9]. -/
@[category research open, question, AMS 54]
theorem problem_768 :
    ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧ HalfHomogeneous X ∧
      Indecomposable X ∧ Chainable X := by
  sorry

/-- Problem 769 (Problem 3.13). Is there a half-homogeneous indecomposable
circle-like continuum? Pyrih and Vejnar constructed one [PV13, §2]. -/
@[category research solved, question, AMS 54]
theorem problem_769 :
    ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧ HalfHomogeneous X ∧
      Indecomposable X ∧ CircleLike X := by
  sorry

/-- Problem 770 (Problem 3.15). Is the Hawaiian earring the only half-homogeneous
hereditarily locally connected continuum that is not a finite graph? -/
@[category research open, question, AMS 54]
theorem problem_770 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → HalfHomogeneous X →
      (∀ A : Set X, IsSubcontinuum A → LocallyConnectedSpace A) → ¬ IsFiniteGraph X →
      Nonempty (X ≃ₜ HawaiianEarring) := by
  sorry

/-- The cone on $X$ collapses $X \times \{1\}$ to one point. -/
abbrev Cone (X : Type*) :=
  Quot (fun a b : X × unitInterval ↦ a.2 = 1 ∧ b.2 = 1)

/-- The closed $n$-cell, modeled by the unit cube. -/
abbrev Cube (n : ℕ) := Fin n → unitInterval

/-- The $n$-sphere, modeled by the boundary of the $(n+1)$-cube. -/
abbrev CubeSphere (n : ℕ) := {p : Cube (n + 1) // ∃ i, p i = 0 ∨ p i = 1}

/-- A closed copy of $X$ in any metrizable space admits a continuous retraction. -/
def AbsoluteRetract (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type) (_ : TopologicalSpace Y), MetrizableSpace Y →
    ∀ f : X → Y, IsClosedEmbedding f → ∃ r : Y → X, Continuous r ∧ Function.LeftInverse r f

/-- Problem 772 (Problem 4.3). For $n = 2$ or $3$, must an $n$-dimensional continuum
with a half-homogeneous cone be an $n$-cell or an $n$-sphere? -/
@[category research open, question, AMS 54]
theorem problem_772 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      ∀ n : ℕ, (n = 2 ∨ n = 3) → HasLebesgueCoveringDimensionEq X n →
        HalfHomogeneous (Cone X) → Nonempty (X ≃ₜ Cube n) ∨ Nonempty (X ≃ₜ CubeSphere n) := by
  sorry

/-- Problem 772 (Problem 4.3), Peano case. For $n = 2$ or $3$, must an $n$-dimensional
Peano continuum with a half-homogeneous cone be an $n$-cell or an $n$-sphere? -/
@[category research open, question, AMS 54]
theorem problem_772_peano :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → LocallyConnectedSpace X →
      ∀ n : ℕ, (n = 2 ∨ n = 3) → HasLebesgueCoveringDimensionEq X n →
        HalfHomogeneous (Cone X) → Nonempty (X ≃ₜ Cube n) ∨ Nonempty (X ≃ₜ CubeSphere n) := by
  sorry

/-- Problem 773 (Problem 4.4). Must a half-homogeneous cone over a finite-dimensional
continuum be a cell? -/
@[category research open, question, AMS 54]
theorem problem_773 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      (∃ n, HasLebesgueCoveringDimensionLE X n) → HalfHomogeneous (Cone X) →
      ∃ m, Nonempty (Cone X ≃ₜ Cube m) := by
  sorry

/-- Problem 773 (Problem 4.4), Peano case. Must a half-homogeneous cone over a
finite-dimensional Peano continuum be a cell? -/
@[category research open, question, AMS 54]
theorem problem_773_peano :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → LocallyConnectedSpace X →
      (∃ n, HasLebesgueCoveringDimensionLE X n) → HalfHomogeneous (Cone X) →
      ∃ m, Nonempty (Cone X ≃ₜ Cube m) := by
  sorry

/-- Problem 774 (Problem 4.13). Must a contractible continuum with a half-homogeneous
cone be an absolute retract? -/
@[category research open, question, AMS 54]
theorem problem_774 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → ContractibleSpace X →
      HalfHomogeneous (Cone X) → AbsoluteRetract X := by
  sorry

/-- Problem 775 (Problem 4.13). Must a locally connected contractible continuum
with a half-homogeneous cone be an absolute retract? -/
@[category research open, question, AMS 54]
theorem problem_775 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X → ContractibleSpace X →
      LocallyConnectedSpace X → HalfHomogeneous (Cone X) → AbsoluteRetract X := by
  sorry

attribute [local instance] TopologicalSpace.vietoris

/-- Problem 778 (Problem 5.5). Must $X$ be an arc or a simple closed curve if
$C(X)$ is half-homogeneous? -/
@[category research open, question, AMS 54]
theorem problem_778 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HalfHomogeneous (Continua X) → IsArc X ∨ IsSimpleClosedCurve X := by
  sorry

/-- Problem 779 (Problem 5.5). Must $X$ be an arc or a simple closed curve if
$C(X)$ is finite-dimensional and half-homogeneous? -/
@[category research open, question, AMS 54]
theorem problem_779 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HalfHomogeneous (Continua X) → (∃ n, HasLebesgueCoveringDimensionLE (Continua X) n) →
      IsArc X ∨ IsSimpleClosedCurve X := by
  sorry

/-- Problem 780 (Problem 5.8). If $C(X)$ is half-homogeneous, must it have
finite covering dimension? -/
@[category research open, question, AMS 54]
theorem problem_780 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HalfHomogeneous (Continua X) → ∃ n, HasLebesgueCoveringDimensionLE (Continua X) n := by
  sorry

/-- Problem 780 (Problem 5.8), stronger form. If $C(X)$ is half-homogeneous,
must $\dim C(X) = 2$? -/
@[category research open, question, AMS 54]
theorem problem_780_two :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HalfHomogeneous (Continua X) → HasLebesgueCoveringDimensionEq (Continua X) 2 := by
  sorry

/-- Problem 781 (Problem 5.8). If $C(X)$ is half-homogeneous, must $X$ be decomposable? -/
@[category research open, question, AMS 54]
theorem problem_781 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HalfHomogeneous (Continua X) → ¬ Indecomposable X := by
  sorry

/-- Problem 782 (Problem 5.8). If $C(X)$ is half-homogeneous, must $\dim X = 1$? -/
@[category research open, question, AMS 54]
theorem problem_782 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HalfHomogeneous (Continua X) → HasLebesgueCoveringDimensionEq X 1 := by
  sorry

/-- Problem 782 (Problem 5.8), stronger form. If $C(X)$ is half-homogeneous,
must $X$ be hereditarily decomposable? -/
@[category research open, question, AMS 54]
theorem problem_782_hereditary :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HalfHomogeneous (Continua X) → HereditarilyDecomposable X := by
  sorry

/-- Problem 783 (Problem 5.8). If $C(X)$ is finite-dimensional and half-homogeneous,
must $X$ be hereditarily decomposable? -/
@[category research open, question, AMS 54]
theorem problem_783 :
    ∀ (X : Type) (_ : TopologicalSpace X), MetricContinuum X →
      HalfHomogeneous (Continua X) → (∃ n, HasLebesgueCoveringDimensionLE (Continua X) n) →
      HereditarilyDecomposable X := by
  sorry

/-- Problem 785 (Problem 5.10). Can $C(X)$ have finite dimension while each
singleton lies in the manifold interior of some $2$-cell in $C(X)$? -/
@[category research open, question, AMS 54]
theorem problem_785 :
    ∃ (X : Type) (_ : TopologicalSpace X), MetricContinuum X ∧
      (∃ n, HasLebesgueCoveringDimensionLE (Continua X) n) ∧
      ∀ x : X, ∃ f : Cube 2 → Continua X, IsEmbedding f ∧
        ∃ t : Cube 2, (∀ i, 0 < t i ∧ t i < 1) ∧ (f t).val = {x} := by
  sorry

end OpenProblemsInTopologyII.Chapter36
