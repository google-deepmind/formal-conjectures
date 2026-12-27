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
# Problem 17.7

by A. Abdollahi

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.7.
- A. Abdollahi, *Engel elements in groups*, [arXiv:1002.0309](https://arxiv.org/abs/1002.0309).
-/

@[expose] public section

open Group

namespace Kourovka.«17.7»

/--
(a) Is there a group in which the set of right Engel elements does not form a subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_7.parts.i :
    ∃ (G : Type) (_ : Group G),
      ¬ ∃ H : Subgroup G, (H : Set G) = {x : G | IsRightEngel x} := by
  sorry

/--
(b) Is there a group in which the set of bounded right Engel elements does not form a
subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_7.parts.ii :
    ∃ (G : Type) (_ : Group G),
      ¬ ∃ H : Subgroup G, (H : Set G) = {x : G | IsBoundedRightEngel x} := by
  sorry

/-- Every bounded right Engel element is a right Engel element. -/
@[category test, AMS 20]
theorem isRightEngel_of_isBoundedRightEngel {G : Type*} [Group G] {x : G}
    (h : IsBoundedRightEngel x) : IsRightEngel x := by
  obtain ⟨n, hn⟩ := h
  exact fun y => ⟨n, hn y⟩

end Kourovka.«17.7»
