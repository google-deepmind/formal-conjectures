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
# Efimov's problem

*References:*
- [Ha07] Klaas Pieter Hart, *Efimov's problem*, in E. Pearl (ed.),
  *Open Problems in Topology II*, Elsevier, 2007, Chapter 18, pp. 171–177.
  Problem numbers refer to the printed edition.
- [DS13] Alan Dow and Saharon Shelah, [An Efimov space from Martin's Axiom](
  https://webpages.charlotte.edu/~adow/F1095finB.pdf), Houston J. Math. 39 (2013), 1423–1435.
- [BD22] Will Brian and Alan Dow, [Small cardinals and small Efimov spaces](
  https://doi.org/10.1016/j.apal.2021.103043), Ann. Pure Appl. Logic 173 (2022), 103043, §6.

All spaces in these questions are infinite. A nontrivial convergent sequence can be
taken injective, since in a Hausdorff space a convergent sequence that is not eventually
constant has infinite range and hence has an injective subsequence.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter18

open Filter Topology
open scoped Cardinal

/-- An injective sequence converges to some point of $X$. -/
def HasConvergentSequence (X : Type) [TopologicalSpace X] : Prop :=
  ∃ s : ℕ → X, s.Injective ∧ ∃ x : X, Tendsto s atTop (𝓝 x)

/--
Problem 397 (Efimov). Does every infinite compact Hausdorff space contain a nontrivial
convergent sequence or a homeomorphic copy of $\beta\mathbb{N}$?

A negative answer is consistent with ZFC. Whether a counterexample can be constructed
in ZFC is open [BD22]. This states the topological question, not a consistency assertion.
-/
@[category research open, question, AMS 3 54]
theorem problem_397 :
    ∀ (X : Type) (_ : TopologicalSpace X), Infinite X → CompactSpace X → T2Space X →
      HasConvergentSequence X ∨ ∃ f : StoneCech ℕ → X, IsEmbedding f := by
  sorry

/--
The hypothesis $\mathrm{MA} + \neg\mathrm{CH}$ of Questions 1 and 2.
Stronger conditions are smaller, so dense sets are coinitial. The countable chain
condition says that any set of pairwise incompatible conditions is countable.
-/
def maNotCH : Prop :=
  (ℵ₁ : Cardinal.{0}) < 𝔠 ∧
    ∀ (P : Type) (_ : PartialOrder P), Nonempty P →
      (∀ A : Set P, A.Pairwise (fun p q ↦ ¬ ∃ r, r ≤ p ∧ r ≤ q) → A.Countable) →
      ∀ D : Set (Set P), #D < 𝔠 → (∀ d ∈ D, IsCoinitial d) →
        ∃ G : Order.PFilter P, ∀ d ∈ D, ∃ p ∈ d, p ∈ G

end OpenProblemsInTopologyII.Chapter18
