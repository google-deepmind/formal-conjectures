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
# Conjecture 17.69

by V. D. Mazurov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.69.
-/

@[expose] public section

namespace Kourovka.«17.69»

/--
Let $G$ be a group of prime exponent acting freely on a non-trivial abelian group. Is $G$
cyclic?

The group $G$ acts on the abelian group $A$ by automorphisms, and the action is free if no
non-identity element of $G$ fixes a non-zero element of $A$. The hypothesis $g^p = 1$ for all
$g$ allows the trivial group (exponent $1$), which is cyclic.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_69 :
    ∀ (G : Type) (_ : Group G) (A : Type) (_ : AddCommGroup A) (_ : DistribMulAction G A)
      (p : ℕ), p.Prime → (∀ g : G, g ^ p = 1) → Nontrivial A →
        (∀ (g : G) (a : A), g • a = a → g = 1 ∨ a = 0) → IsCyclic G := by
  sorry

end Kourovka.«17.69»
