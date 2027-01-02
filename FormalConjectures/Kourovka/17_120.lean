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
# Conjecture 17.120

by N. S. Chernikov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.120.
-/

@[expose] public section

namespace Kourovka.«17.120»

/--
Is a residually finite group all of whose subgroups of infinite index are finite necessarily
cyclic-by-finite?

A group is cyclic-by-finite if it has a cyclic subgroup of finite index (its normal core is then a
cyclic normal subgroup of finite index). Mathlib's `Subgroup.index` is $0$ for infinite index.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_120 :
    ∀ (G : Type) (_ : Group G), Group.ResiduallyFinite G →
      (∀ H : Subgroup G, H.index = 0 → Finite H) →
        ∃ C : Subgroup G, IsCyclic C ∧ C.FiniteIndex := by
  sorry

end Kourovka.«17.120»
