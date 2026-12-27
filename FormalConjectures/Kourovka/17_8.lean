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
# Problem 17.8

by A. Abdollahi

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.8.
- A. Abdollahi, *Engel elements in groups*, [arXiv:1002.0309](https://arxiv.org/abs/1002.0309).
-/

@[expose] public section

open Group

namespace Kourovka.«17.8»

/--
(a) Is there a group containing a right Engel element which is not a left Engel element?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_8.parts.i :
    ∃ (G : Type) (_ : Group G) (x : G), IsRightEngel x ∧ ¬ IsLeftEngel x := by
  sorry

/--
(b) Is there a group containing a bounded right Engel element which is not a left Engel
element?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_8.parts.ii :
    ∃ (G : Type) (_ : Group G) (x : G), IsBoundedRightEngel x ∧ ¬ IsLeftEngel x := by
  sorry

/-- Iterated commutators starting with the identity element are trivial. -/
@[category test, AMS 20]
theorem engelCommutator_one {G : Type*} [Group G] (y : G) (n : ℕ) :
    engelCommutator (1 : G) y n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [engelCommutator, ih]

end Kourovka.«17.8»
