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
# Conjecture 11.87

by V. A. Roman'kov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.87.
-/

@[expose] public section

namespace Kourovka.«11.87»

/--
(Well-known problem). Is the automorphism group of a free metabelian group of rank $n\geqslant 4$
finitely presented?

The free metabelian group of rank $n$ is $F_n/F_n''$, the quotient of the free group $F_n$ by the
second term of its derived series.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_87 :
    ∀ n : ℕ, 4 ≤ n →
      Group.IsFinitelyPresented
        (MulAut (FreeGroup (Fin n) ⧸ Subgroup.derivedSeries (FreeGroup (Fin n)) 2)) := by
  sorry

end Kourovka.«11.87»
