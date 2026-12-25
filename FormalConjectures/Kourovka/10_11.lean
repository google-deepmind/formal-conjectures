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
# Conjecture 10.11

by R. I. Grigorchuk

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.11.
-/

@[expose] public section

namespace Kourovka.«10.11»

/--
Is it true that every finitely presented group contains either a free subsemigroup on two generators
or a nilpotent subgroup of finite index?

The elements $a,b$ generate a free subsemigroup on two generators if distinct non-empty words in
$a$ and $b$ (without inverses) have distinct values.
-/
@[category research open, question, AMS 20]
theorem kourovka_10_11 :
    ∀ (G : Type) (_ : Group G), Group.IsFinitelyPresented G →
      (∃ a b : G, Function.Injective (FreeSemigroup.lift ![a, b])) ∨
        ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  sorry

end Kourovka.«10.11»
