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
# Conjecture 21.146

by M. C. B. Zaremsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.146.
-/

@[expose] public section

namespace Kourovka.«21.146»

/--
For $n \ge 3$, does every group of type $F_{n-1}$ embed as a subgroup of a group of
type $F_n$?
-/
@[category research open, question, AMS 20 55]
theorem kourovka_21_146 :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (G : Type) [Group G], HasTypeF (n - 1) G →
        ∃ (H : Type) (_ : Group H), HasTypeF n H ∧
          ∃ φ : G →* H, Function.Injective φ := by
  sorry

/--
Stronger form of Problem 21.146: for $n \ge 3$, does every group of type $F_{n-1}$
embed as a subgroup of a group of type $F_\infty$?
-/
@[category research open, question, AMS 20 55]
theorem kourovka_21_146_finfty :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (G : Type) [Group G], HasTypeF (n - 1) G →
        ∃ (H : Type) (_ : Group H), HasTypeFInfty H ∧
          ∃ φ : G →* H, Function.Injective φ := by
  sorry

end Kourovka.«21.146»
