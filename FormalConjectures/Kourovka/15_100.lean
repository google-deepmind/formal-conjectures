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
# Conjecture 15.100

by A. K. Shlëpkin

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.100.
-/

@[expose] public section

namespace Kourovka.«15.100»

/--
Is a periodic group locally finite if it has a non-cyclic subgroup of order 4 that coincides with
its centralizer?

A group is locally finite if every finitely generated subgroup is finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_100 :
    ∀ (G : Type) (_ : Group G), IsMulTorsion G → ∀ H : Subgroup G, Nat.card H = 4 →
      ¬ IsCyclic H → Subgroup.centralizer (H : Set G) = H →
        ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) := by
  sorry

end Kourovka.«15.100»
