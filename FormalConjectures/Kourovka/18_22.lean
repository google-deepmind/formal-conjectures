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
# Conjecture 18.22

by G. M. Bergman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.22.
-/

@[expose] public section

namespace Kourovka.«18.22»

/--
(H. Neumann). Is the Kostrikin variety of all locally finite groups of given prime exponent $p$
determined by finitely many identities?

A group is locally finite if all its finitely generated subgroups are finite. The variety is given
by the set of all laws that hold in every locally finite group satisfying $x^p=1$. By Kostrikin's
theorem the groups satisfying these laws are exactly the locally finite groups satisfying $x^p=1$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_22 :
    ∀ p : ℕ, p.Prime →
      Group.FinitelyBased {w | ∀ (G : Type) (_ : Group G), (∀ K : Subgroup G, K.FG → Finite K) →
        (∀ g : G, g ^ p = 1) → Group.IsLaw w G} := by
  sorry

end Kourovka.«18.22»
