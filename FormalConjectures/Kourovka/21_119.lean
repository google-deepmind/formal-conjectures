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
# Conjecture 21.119

by E. Schesler

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.119.
-/

@[expose] public section

namespace Kourovka.«21.119»

/--
Does there exist a group $G$ that contains a family $(G_n)_{n \in \mathbb{N}}$ of
finite-index subgroups such that for every $n$ there is a homomorphism
$f_n : G_n \to \mathbb{Z}$ whose kernel is of type $F_n$, but not of type $F_{n+1}$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_119 :
    ∃ (G : Type) (_ : Group G) (H : ℕ → Subgroup G),
      (∀ n, (H n).FiniteIndex) ∧
      ∀ n, ∃ f : H n →* Multiplicative ℤ,
        HasTypeF n f.ker ∧ ¬ HasTypeF (n + 1) f.ker := by
  sorry

end Kourovka.«21.119»
