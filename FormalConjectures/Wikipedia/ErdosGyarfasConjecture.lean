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
# Erdős–Gyárfás Conjecture

Every finite simple graph with minimum degree at least 3 contains a simple cycle whose length is a
power of two.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s_conjecture)
-/

@[expose] public section

namespace ErdosGyarfasConjecture

variable {V : Type*} [Fintype V]

open scoped Classical in
/--
Every finite simple graph with minimum degree at least 3 contains a simple cycle whose length is a
power of two.
-/
@[category research open, AMS 5]
theorem erdos_gyarfas_conjecture (G : SimpleGraph V) [Nonempty V]
    (hG : 3 ≤ G.minDegree) :
    ∃ k : ℕ, 2 ^ k ∈ G.cycleLengths := by
  sorry

end ErdosGyarfasConjecture
