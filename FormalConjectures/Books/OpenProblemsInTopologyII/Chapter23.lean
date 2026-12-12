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
# The metrization problem for Fréchet groups

*References:*
* J. T. Moore and S. Todorčević, *The metrization problem for Fréchet groups*, in
  E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007, Chapter 23, pp. 201–206.
* J. Brendle and M. Hrušák, *Countable Fréchet Boolean groups: an independence result*,
  Journal of Symbolic Logic 74 (2009), 1061–1068, §1.
* M. Hrušák and U. A. Ramos-García, *Malykhin's problem*, Advances in Mathematics 262
  (2014), 193–212.

All groups in the chapter are Hausdorff. The independence results below are recorded
in prose. The Lean statements concern topological spaces and groups in the ambient universe.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter23

open TopologicalSpace
open scoped Cardinal symmDiff

/--
Problem 1 (431, Malykhin). Is every separable Fréchet–Urysohn topological group metrizable?

This is independent of ZFC. Hrušák and Ramos-García constructed a model in which the
answer is yes. Under $\mathfrak p > \aleph_1$, the answer is no by Example 3 of the chapter.
-/
@[category research solved, question, AMS 3 22 54]
theorem problem_431 :
    ∀ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G → T2Space G →
      SeparableSpace G → FrechetUrysohnSpace G → MetrizableSpace G := by
  sorry

/--
Question 1 (432) asks whether the Boolean group of finite subsets of $\mathbb N$
admits a nonmetrizable Hausdorff Fréchet–Urysohn group topology. Inversion is the
identity, so it suffices to require joint continuity of symmetric difference.

Under $\mathfrak p > \aleph_1$ such a topology exists (Brendle and Hrušák, §1).
In the model of Hrušák and Ramos-García none exists, since this group is countable.
-/
def HasBooleanExample : Prop :=
  ∃ _ : TopologicalSpace (Finset ℕ),
    T2Space (Finset ℕ) ∧ FrechetUrysohnSpace (Finset ℕ) ∧ ¬ MetrizableSpace (Finset ℕ) ∧
      Continuous (fun p : Finset ℕ × Finset ℕ ↦ p.1 ∆ p.2)

/--
Question 2 (433). If a nonmetrizable separable Fréchet–Urysohn group exists, can one
take the group to be $([\mathbb N]^{<\omega},\triangle)$?
-/
@[category research open, question, AMS 3 22 54]
theorem problem_433 :
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧
      SeparableSpace G ∧ FrechetUrysohnSpace G ∧ ¬ MetrizableSpace G) → HasBooleanExample := by
  sorry

/--
The Open Coloring Axiom as stated in §2. Every open graph on a separable metric space
admits a countable coloring or contains an uncountable clique.
-/
def OpenColoringAxiom : Prop :=
  ∀ (X : Type) (_ : MetricSpace X), SeparableSpace X → ∀ G : SimpleGraph X,
    IsOpen {p : X × X | G.Adj p.1 p.2} →
      Nonempty (G.Coloring ℕ) ∨ ∃ s : Set X, ¬ s.Countable ∧ G.IsClique s

/-- An $\omega$-splitting family consists of infinite subsets of $\mathbb N$ and has
a single member simultaneously splitting each set in any given sequence of infinite sets. -/
def IsOmegaSplitting (F : Set (Set ℕ)) : Prop :=
  (∀ s ∈ F, s.Infinite) ∧
    ∀ A : ℕ → Set ℕ, (∀ n, (A n).Infinite) →
      ∃ s ∈ F, ∀ n, (A n ∩ s).Infinite ∧ (A n \ s).Infinite

/--
Question 6 (437, Hrušák). Assume OCA and that each $\omega$-splitting family contains an
$\omega$-splitting subfamily of size $\aleph_1$. Is every separable Fréchet–Urysohn group
metrizable? Question 5 (436) separately asks about the consistency of the two hypotheses.
-/
@[category research open, question, AMS 3 22 54]
theorem problem_437 :
    OpenColoringAxiom →
      (∀ F : Set (Set ℕ), IsOmegaSplitting F → ∃ H ⊆ F, #H = ℵ₁ ∧ IsOmegaSplitting H) →
      ∀ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G → T2Space G →
        SeparableSpace G → FrechetUrysohnSpace G → MetrizableSpace G := by
  sorry

end OpenProblemsInTopologyII.Chapter23
