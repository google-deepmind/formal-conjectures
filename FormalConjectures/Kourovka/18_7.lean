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
# Problem 18.7

by V. S. Atabekyan

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.7.
-/

@[expose] public section

namespace Kourovka.«18.7»

/--
Let $n \geqslant 665$ be odd and let $m > 2$. Is the group of outer automorphisms of the free
Burnside group $B(m, n)$ complete, that is, does it have trivial center and only inner
automorphisms?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_7 :
    ∀ (m n : ℕ), 2 < m → 665 ≤ n → Odd n →
      Subgroup.center (OuterAutomorphisms (Burnside (Fin m) n)) = ⊥ ∧
        ∀ φ : MulAut (OuterAutomorphisms (Burnside (Fin m) n)),
          ∃ a : OuterAutomorphisms (Burnside (Fin m) n), φ = MulAut.conj a := by
  sorry

end Kourovka.«18.7»
