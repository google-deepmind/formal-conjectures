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
# Conjecture 20.70(b)

by A. Yu. Olshanskii

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.70.
-/

@[expose] public section

namespace Kourovka.«20.70b»

/--
As a strengthening of the Burnside restriction, for every pair $(k,n)$ of positive integers, let a
group $G$ satisfy condition $C_{k,n}$ if every $k$-generated subgroup of $G$ is finite of order at
most $n$. Is it true that for any $n$ the condition $C_{2,n}$ implies local finiteness?

(For example, all groups with condition $C_{2,20}$ are metabelian, and therefore locally finite.)
Parts (a) and (c) are not stated here. A group is locally finite if every finitely generated
subgroup is finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_70b :
    ∀ (n : ℕ) (G : Type) (_ : Group G),
      (∀ a b : G, Finite (Subgroup.closure {a, b}) ∧ Nat.card (Subgroup.closure {a, b}) ≤ n) →
        ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) := by
  sorry

end Kourovka.«20.70b»
