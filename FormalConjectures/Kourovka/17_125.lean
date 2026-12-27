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
# Conjecture 17.125

by P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 17.125.

- [LMS12] A. Lucchini, M. Morigi and P. Shumyatsky, *Boundedly generated subgroups of finite
  groups*, Forum Math., 24 (2012), 875–887.
-/

@[expose] public section

namespace Kourovka.«17.125»

/--
Does every finite group $G$ contain a pair of conjugate elements $a,b$ such that
$\pi(G)=\pi(\langle a,b\rangle)$?

Here $\pi(G)$ is the set of prime divisors of $|G|$. The elements $a$ and $b$ may be equal, as
they must be in an abelian group.

The notebook says that this is true for soluble groups. Every finite group $G$ contains a
$2$-generator subgroup $H$ such that $\pi(G)=\pi(H)$ [LMS12].
-/
@[category research open, question, AMS 20]
theorem kourovka_17_125 :
    ∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b : G, IsConj a b ∧
        (Nat.card (Subgroup.closure ({a, b} : Set G))).primeFactors =
          (Nat.card G).primeFactors := by
  sorry

end Kourovka.«17.125»
