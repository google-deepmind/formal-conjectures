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
# Twenty problems in set-theoretic topology

*References:*
- M. Hrušák and J. T. Moore, *Introduction: Twenty problems in set-theoretic topology*,
  in E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007, Chapter 10, pp. 111–113.
- A. Dow, *Sequential order*, ibid., Chapter 12, pp. 125–127.
- I. Farah, *The fourth head of $\beta\mathbb N$*, ibid., Chapter 14, pp. 135–142.
- J. T. Moore, [Some of the combinatorics related to Michael's problem](
  https://pi.math.cornell.edu/~justin/Ftp/MichaelProblem.pdf), §1.

This introductory list has its own numbering. For questions repeated later, we use
the later chapter's marginal numbers where available. The statements concern the
spaces themselves, without additional set-theoretic assumptions.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter10

open TopologicalSpace Set

/-- Problem 2 (Arhangel'skiĭ and Franklin). Is there a single finite bound on
the sequential orders of all compact Hausdorff sequential spaces? In a sequential
space this asks whether iterated sequential closure reaches closure by that stage
for every subset. Under CH there are examples of order $\omega_1$ (Chapter 12). -/
@[category research open, question, AMS 3 54]
theorem problem_2 :
    ∃ n : ℕ, ∀ (X : Type) (_ : TopologicalSpace X), CompactSpace X → T2Space X →
      SequentialSpace X → ∀ A : Set X, seqClosure^[n] A = closure A := by
  sorry

/-- Chapter 12, Question 1 (330). Is there a compact Hausdorff sequential space
whose sequential order exceeds two? It suffices to test whether some set has a
second sequential closure which is not sequentially closed. -/
@[category research open, question, AMS 3 54]
theorem problem_330 :
    ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧
      SequentialSpace X ∧ ∃ A : Set X, ¬ IsSeqClosed (seqClosure (seqClosure A)) := by
  sorry

/-- Problem 10 (Arhangel'skiĭ). Is there a nondiscrete extremally disconnected
Hausdorff topological group? The group need not be countable. -/
@[category research open, question, AMS 3 22 54]
theorem problem_10 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧
      T2Space G ∧ ExtremallyDisconnected G ∧ ¬ DiscreteTopology G := by
  sorry

/-- Problem 11 (Dow), also Chapter 14, Question 2 (347) in counterexample form.
Is every extremally disconnected Hausdorff continuous image of the Stone–Čech
remainder of the discrete natural numbers separable? -/
@[category research open, question, AMS 3 54]
theorem problem_347 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → ExtremallyDisconnected X →
      (∃ f : {x : StoneCech ℕ // x ∉ range (stoneCechUnit : ℕ → StoneCech ℕ)} → X,
        Continuous f ∧ Function.Surjective f) → SeparableSpace X := by
  sorry

/-- Problem 17 (Hušek). Is every compact Hausdorff space with a small diagonal
metrizable? For each uncountable subset of the square off the diagonal there must
be an open neighborhood of the diagonal missing uncountably many of its points. -/
@[category research open, question, AMS 3 54]
theorem problem_17 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      (∀ A : Set (X × X), ¬ A.Countable → (∀ p ∈ A, p.1 ≠ p.2) →
        ∃ U : Set (X × X), IsOpen U ∧ (∀ x, (x, x) ∈ U) ∧ ¬ (A \ U).Countable) →
      MetrizableSpace X := by
  sorry

/-- Problem 20 (Michael). Does a regular Lindelöf space exist whose product with
the irrationals is not Lindelöf? We use the regularity convention of Moore's paper. -/
@[category research open, question, AMS 3 54]
theorem problem_20 :
    ∃ (X : Type) (_ : TopologicalSpace X), T3Space X ∧ LindelofSpace X ∧
      ¬ LindelofSpace (X × {x : ℝ // Irrational x}) := by
  sorry

end OpenProblemsInTopologyII.Chapter10
