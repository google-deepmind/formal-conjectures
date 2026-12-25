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
# Conjecture 18.61

by D. V. Lytkina

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.61.
-/

@[expose] public section

namespace Kourovka.«18.61»

/--
Is a 2-group nilpotent if all its finite subgroups are nilpotent of class at most 3? This is true
if 3 is replaced by 2.

A $2$-group is a group in which the order of every element is a power of $2$ (`IsPGroup 2 G`).
A group is nilpotent of class at most $3$ exactly when the fourth term of its lower central
series is trivial; in Mathlib's indexing this is `Subgroup.lowerCentralSeries H 3 = ⊥`.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_61 :
    ∀ (G : Type) (_ : Group G), IsPGroup 2 G →
      (∀ H : Subgroup G, Finite H → Subgroup.lowerCentralSeries H 3 = ⊥) →
        Group.IsNilpotent G := by
  sorry

end Kourovka.«18.61»
