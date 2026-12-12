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
# The Scarborough–Stone problem

*Reference:* J. E. Vaughan, *The Scarborough–Stone problem*, in E. Pearl (ed.),
*Open Problems in Topology II*, Elsevier, 2007, Chapter 29, pp. 249–256.

Vaughan assumes that all spaces are Hausdorff. The products below have the product topology
and the index sets are arbitrary. Problem 1.2 asks for a construction in ZFC, so the
existence statement has no additional set-theoretic hypotheses.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter29

/--
Problem 1.1 (517). Must a product of sequentially compact Hausdorff spaces be countably
compact? Nyikos and Vaughan gave a counterexample, as recalled in Theorem 3.3 of the chapter.
-/
@[category research solved, question, AMS 54]
theorem problem_517 :
    ¬ ∀ (ι : Type) (X : ι → Type) (_ : ∀ i, TopologicalSpace (X i)),
      (∀ i, T2Space (X i)) → (∀ i, SeqCompactSpace (X i)) →
        CountablyCompactSpace (∀ i, X i) := by
  sorry

/-- Problem 1.2 (518). Is there a family of sequentially compact Tychonoff spaces
whose product fails to be countably compact? -/
@[category research open, question, AMS 3 54]
theorem problem_518 :
    ∃ (ι : Type) (X : ι → Type) (_ : ∀ i, TopologicalSpace (X i)),
      (∀ i, T35Space (X i)) ∧ (∀ i, SeqCompactSpace (X i)) ∧
        ¬ CountablyCompactSpace (∀ i, X i) := by
  sorry

/-- Problem 6.1 (519). Is every product of sequentially compact Hausdorff topological
groups countably compact? -/
@[category research open, question, AMS 22 54]
theorem problem_519 :
    ∀ (ι : Type) (G : ι → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, TopologicalSpace (G i)),
      (∀ i, IsTopologicalGroup (G i)) → (∀ i, T2Space (G i)) →
        (∀ i, SeqCompactSpace (G i)) → CountablyCompactSpace (∀ i, G i) := by
  sorry

end OpenProblemsInTopologyII.Chapter29
