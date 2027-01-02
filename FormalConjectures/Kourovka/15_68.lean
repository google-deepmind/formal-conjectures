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
# Problem 15.68

by A. Yu. Olshanskii

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.68.
-/

@[expose] public section

namespace Kourovka.«15.68»

/--
Does there exist an infinite finitely generated $2$-group (of finite exponent) all of whose proper
subgroups are locally finite?

The group is a $2$-group of finite exponent when `Monoid.exponent G` is a positive power of $2$.
A group is locally finite if every finitely generated subgroup is finite; here this is asked of
every proper subgroup $H < G$, in the form: every finitely generated subgroup of $H$ is finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_68 :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧
      (∃ k : ℕ, 0 < k ∧ Monoid.exponent G = 2 ^ k) ∧
      ∀ H : Subgroup G, H ≠ ⊤ →
        ∀ K : Subgroup G, K ≤ H → K.FG → Finite K := by
  sorry

end Kourovka.«15.68»
