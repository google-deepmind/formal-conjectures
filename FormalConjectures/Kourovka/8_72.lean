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
# Conjecture 8.72

by C. Y. Tang

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 8.72.
-/

@[expose] public section

namespace Kourovka.«8.72»

/--
Does there exist a finitely presented group $G$ which is not free or cyclic of prime order, having
the property that every proper subgroup of $G$ is free?
-/
@[category research open, question, AMS 20]
theorem kourovka_8_72 :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ ¬ IsFreeGroup G ∧
      ¬ (Nat.card G).Prime ∧ ∀ H : Subgroup G, H ≠ ⊤ → IsFreeGroup H := by
  sorry

end Kourovka.«8.72»
