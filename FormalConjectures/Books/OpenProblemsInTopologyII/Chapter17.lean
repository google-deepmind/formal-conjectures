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
# Selection problems for hyperspaces

*Reference:* V. Gutev and T. Nogura, *Selection problems for hyperspaces*, in
E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007, Chapter 17, pp. 161–170.

Throughout the chapter, spaces are infinite and Hausdorff. Selections are continuous
in the relative Vietoris topology. The chapter calls a space totally disconnected
if every singleton is an intersection of clopen sets (p. 167). This is
`TotallySeparatedSpace` in Mathlib.

* [HM09] M. Hrušák and I. Martínez-Ruiz, *Selections and weak orderability*,
  Fund. Math. 203 (2009), 1–20.
* [HM10] M. Hrušák and I. Martínez-Ruiz, *Spaces determined by selections*,
  Topology Appl. 157 (2010), 1448–1453.
* [G14] V. Gutev, *Selections and hyperspaces*, in *Recent Progress in General
  Topology III*, Springer, 2014, pp. 535–579.
* [G25] V. Gutev, *Extension of hyperspace selections*, https://arxiv.org/abs/2310.19085
* [G26] V. Gutev, *On the variety of hyperspace selections*, https://arxiv.org/abs/2606.01431
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter17

open TopologicalSpace Set

/-- A continuous selection on $D$. The values of $f$ outside $D$ are immaterial.
Any map from $D$ to a nonempty $X$ extends to a function on all subsets of $X$. -/
def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

/-- The family $D$ admits a continuous selection. -/
def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

/-- The family $\mathcal F_n(X)$ of nonempty sets with at most $n$ points.
All such sets are closed in a Hausdorff space. -/
def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- The hyperspace $\mathcal F(X)$ of nonempty closed subsets of $X$. -/
def closedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsClosed s}

/-- Problem 383 (Question 4). Can a space admit a continuous weak selection but
no continuous selection on $\mathcal F_n(X)$ for some $n > 2$? See [G25, Question 43]. -/
@[category research open, question, AMS 54]
theorem problem_383 :
    ∃ (X : Type) (_ : TopologicalSpace X), Infinite X ∧ T2Space X ∧
      HasSelection (finiteFamily X 2) ∧ ∃ n : ℕ, 2 < n ∧ ¬ HasSelection (finiteFamily X n) := by
  sorry

/-- By [G26, Theorem 2.4], a Sorgenfrey well-ordering is a weak ordering for which
every nonempty set closed in the original topology has a least element. -/
def SorgenfreyWellOrderable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ _ : LinearOrder X, t ≤ Preorder.topology X ∧ ∀ s ∈ closedFamily X, ∃ x, IsLeast s x

/-- Problem 388 (Question 9). Must a space with a selection on $\mathcal F(X)$
be Sorgenfrey well-orderable? See [G26, Question 1]. -/
@[category research open, question, AMS 54]
theorem problem_388 :
    ∀ (X : Type) (_ : TopologicalSpace X), Infinite X → T2Space X →
      HasSelection (closedFamily X) → SorgenfreyWellOrderable X := by
  sorry

/-- Problem 389 (Question 10). Must a sequentially compact space with a selection
on $\mathcal F(X)$ be Sorgenfrey well-orderable? See [G26, Question 3]. -/
@[category research open, question, AMS 54]
theorem problem_389 :
    ∀ (X : Type) (_ : TopologicalSpace X), Infinite X → T2Space X → SeqCompactSpace X →
      HasSelection (closedFamily X) → SorgenfreyWellOrderable X := by
  sorry

/-- Points obtained by evaluating a continuous selection on the whole space. -/
def selectionValues (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ∃ f, IsSelection (closedFamily X) f ∧ f univ = x}

/-- Problem 391 (Question 12). In a totally separated space admitting a selection
on $\mathcal F(X)$, must the selection values be dense? See [G26, Question 5]. -/
@[category research open, question, AMS 54]
theorem problem_391 :
    ∀ (X : Type) (_ : TopologicalSpace X), Infinite X → T2Space X → TotallySeparatedSpace X →
      HasSelection (closedFamily X) → Dense (selectionValues X) := by
  sorry

/-- Problem 391 (Question 13). Must the space have a clopen $\pi$-base?
This is equivalent to Question 12 by [G26, Theorem 4.1]. -/
@[category research open, question, AMS 54]
theorem problem_391_clopen :
    ∀ (X : Type) (_ : TopologicalSpace X), Infinite X → T2Space X → TotallySeparatedSpace X →
      HasSelection (closedFamily X) → ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ V ⊆ U, IsClopen V ∧ V.Nonempty := by
  sorry

end OpenProblemsInTopologyII.Chapter17
