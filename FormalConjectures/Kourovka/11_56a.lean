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
# Conjecture 11.56(a)

by A. Mann

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.56.
-/

@[expose] public section

namespace Kourovka.«11.56a»

/--
Does every infinite residually finite group contain an infinite abelian subgroup?

This is equivalent to the following: does every infinite residually finite group contain a
non-identity element with an infinite centralizer? Part (b), about residually $p$-groups, is not
stated here.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_56a :
    ∀ (G : Type) (_ : Group G), Infinite G → Group.ResiduallyFinite G →
      ∃ H : Subgroup G, Infinite H ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  sorry

end Kourovka.«11.56a»
