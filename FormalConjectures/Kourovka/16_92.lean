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
# Conjecture 16.92

by V. Tolstykh

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.92.
-/

@[expose] public section

namespace Kourovka.«16.92»

/--
Let $F$ be an infinitely generated free group. Is $\text{Aut}\,F$ equal to its derived subgroup?

This is true if $F$ is countably generated (R. Bryant, V. A. Roman'kov, J. Algebra, 209 (1998),
713–723).
-/
@[category research open, question, AMS 20]
theorem kourovka_16_92 :
    ∀ (ι : Type), Infinite ι → commutator (MulAut (FreeGroup ι)) = ⊤ := by
  sorry

end Kourovka.«16.92»
