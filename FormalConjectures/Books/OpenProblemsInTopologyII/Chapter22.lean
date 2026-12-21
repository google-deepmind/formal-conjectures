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
# Compact spaces with hereditarily normal squares

*Reference:* Justin Tatch Moore, *Compact spaces with hereditarily normal squares*,
in E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007, Chapter 22, pp. 197–200.
The three questions appear on p. 198.

We use `CompletelyNormalSpace` for hereditary normality, by
`completelyNormalSpace_iff_forall_normalSpace`.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter22

open TopologicalSpace

/-- A space is premetric of degree at most two if it admits a continuous map to a
metric space with at most two points in each fiber. -/
def PremetricOfDegreeAtMostTwo (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (f : X → Y), Continuous f ∧
    ∀ y : Y, (f ⁻¹' {y}).encard ≤ 2

/-- Problem 428 (Question 1). Must a compact Hausdorff space whose square is
hereditarily normal be separable? -/
@[category research open, question, AMS 3 54]
theorem problem_428 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      CompletelyNormalSpace (X × X) → SeparableSpace X := by
  sorry

/-- Problem 429 (Question 2). Must a compact Hausdorff space whose square is
hereditarily normal be premetric of degree at most two? -/
@[category research open, question, AMS 3 54]
theorem problem_429 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      CompletelyNormalSpace (X × X) → PremetricOfDegreeAtMostTwo X := by
  sorry

/--
Problem 430 (Question 3). Suppose a nonmetrizable compact Hausdorff space is premetric
of degree at most two and has a hereditarily normal square. Must there be a $Q$-set
or a Luzin set?

Both are uncountable sets of reals. Every subset of a $Q$-set is relatively $G_\delta$.
A Luzin set meets each meagre subset of $\mathbb R$ in a countable set.
-/
@[category research open, question, AMS 3 54]
theorem problem_430 :
    (∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ CompactSpace X ∧
      ¬ MetrizableSpace X ∧ PremetricOfDegreeAtMostTwo X ∧ CompletelyNormalSpace (X × X)) →
    ∃ s : Set ℝ, ¬ s.Countable ∧
      ((∀ t : Set s, IsGδ t) ∨ (∀ t : Set ℝ, IsMeagre t → (s ∩ t).Countable)) := by
  sorry

end OpenProblemsInTopologyII.Chapter22
