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
# A sharp Lubell bound for families avoiding a chain and an incomparable set

Yuan Si,
*Lubell Bounds and the Poset Ramsey Number of $(A\subsetneq B)\parallel C$*.

*References:*
- [arXiv:2612.37543v1, Conjecture 1.5](https://arxiv.org/pdf/2612.37543v1#page=5)
-/

@[expose] public section

namespace Arxiv.«2612.37543»

/-- A legal family contains neither $\varnothing$ nor $[n]$. It has no three members
$A, B, C$ with $A \subsetneq B$ and $C$ incomparable with both $A$ and $B$. -/
def Legal {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∅ ∉ F ∧ Finset.univ ∉ F ∧
    ¬ ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, A ⊂ B ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B

@[category test, AMS 5]
theorem forbidden : ¬ Legal ({{0}, {0, 1}, {2}} : Finset (Finset (Fin 4))) := by
  intro h
  exact h.2.2 ⟨{0}, by decide, {0, 1}, by decide, {2}, by decide, by decide⟩

/-- Conjecture 1.5. For $n \ge 4$, every legal family $\mathcal{F}$ has Lubell weight
$\lambda_n(\mathcal{F}) = \sum_{A \in \mathcal{F}} \binom{n}{|A|}^{-1}$
at most $1 + \binom{n}{2}^{-1}$, and some legal family attains this bound. -/
@[category research open, AMS 5]
theorem strong_lubell (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest {w : ℚ | ∃ F : Finset (Finset (Fin n)), Legal F ∧
      w = ∑ A ∈ F, (n.choose A.card : ℚ)⁻¹} (1 + (n.choose 2 : ℚ)⁻¹) := by
  sorry

end Arxiv.«2612.37543»
