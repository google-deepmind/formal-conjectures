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
# Problem 11.123

by M. Short

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.123.
-/

@[expose] public section

namespace Kourovka.«11.123»

/-- The sequence of iterated automorphism groups of $G$: its zeroth term is $G$, and each
subsequent term is the automorphism group of the preceding term. -/
def iteratedAut (G : Type) [Group G] : ℕ → GrpCat.{0}
  | 0 => GrpCat.of G
  | n + 1 => GrpCat.of (MulAut (iteratedAut G n))

/--
Does there exist a finite group $G$ for which the sequence
$G, \operatorname{Aut}(G), \operatorname{Aut}(\operatorname{Aut}(G)), \ldots$ contains
infinitely many pairwise non-isomorphic groups?

The answer is affirmative. Balodis's [pinned Lean
theorem](https://github.com/kr1staps237/Automorphism-Towers/blob/cace403353c070b2b164395a886a405ec1ad4458/Solution.lean#L4)
gives a finite starting group whose iterated automorphism groups have orders tending to infinity.
Choosing stages with strictly increasing orders gives the pairwise non-isomorphic subsequence
stated here.
-/
@[category research solved, question, AMS 20]
theorem kourovka_11_123 :
    ∃ (G : Type) (_ : Group G), Finite G ∧
      ∃ s : ℕ → ℕ, ∀ i j : ℕ, i ≠ j →
        ¬ Nonempty (iteratedAut G (s i) ≃* iteratedAut G (s j)) := by
  sorry

/-- The first iterated automorphism group is the automorphism group of $G$. -/
@[category test, AMS 20]
theorem iteratedAut_one (G : Type) [Group G] :
    Nonempty (iteratedAut G 1 ≃* MulAut G) := by
  exact ⟨MulEquiv.refl _⟩

end Kourovka.«11.123»
