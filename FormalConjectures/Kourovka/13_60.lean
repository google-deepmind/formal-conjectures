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
# Problem 13.60

by N. S. Chernikov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.60.
-/

@[expose] public section

namespace Kourovka.«13.60»

open scoped Pointwise

/--
If a locally graded group $G$ is a product of two subgroups of finite special rank, is $G$ of
finite special rank itself?

The answer is affirmative if both factors are periodic groups (N. S. Chernikov, Ukrain. Math. J.,
42, no. 7 (1990), 855–861).
-/
@[category research open, question, AMS 20]
theorem kourovka_13_60 :
    ∀ (G : Type) [Group G], IsLocallyGraded G →
      ∀ A B : Subgroup G, HasFiniteSpecialRank A → HasFiniteSpecialRank B →
        (A : Set G) * (B : Set G) = Set.univ → HasFiniteSpecialRank G := by
  sorry

end Kourovka.«13.60»
