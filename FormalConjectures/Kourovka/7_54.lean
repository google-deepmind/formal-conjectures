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
# Problem 7.54

by N. S. Chernikov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 7.54.
-/

@[expose] public section

namespace Kourovka.«7.54»

open scoped Pointwise

/--
Does there exist a group of infinite special rank which can be represented as a product of two
subgroups of finite special rank?
-/
@[category research open, question, AMS 20]
theorem kourovka_7_54 :
    ∃ (G : Type) (_ : Group G) (A B : Subgroup G),
      HasFiniteSpecialRank A ∧ HasFiniteSpecialRank B ∧
      (A : Set G) * (B : Set G) = Set.univ ∧ ¬ HasFiniteSpecialRank G := by
  sorry

end Kourovka.«7.54»
