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
# Conjecture 21.25

by T. C. Burness

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 21.25.

- [BG22] T. C. Burness and R. M. Guralnick, *On the generation of simple groups by Sylow
  subgroups*, [arXiv:2204.04311](https://arxiv.org/abs/2204.04311).
-/

@[expose] public section

namespace Kourovka.«21.25»

/--
(T. Breuer, R. M. Guralnick). Let $G$ be a finite simple group and let $p_{1},p_{2}$ be any (not
necessarily distinct) prime divisors of $|G|$. Then can we always find Sylow $p_{i}$-subgroups
$H_{i}$ such that $G=\langle H_{1},H_{2}\rangle$?

A cyclic group of prime order is a finite simple group. For such a group $p_1 = p_2 = |G|$ and
$H_1 = H_2 = G$, so the statement holds.

The answer is "yes" for nonabelian $G$ when one of the two primes is $2$. This follows from [BG22]
combined with work of Breuer and Guralnick, as the abstract of [BG22] says.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_25 :
    ∀ (G : Type) (_ : Group G), Finite G → IsSimpleGroup G →
      ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ ∣ Nat.card G → p₂ ∣ Nat.card G →
        ∃ (H₁ : Sylow p₁ G) (H₂ : Sylow p₂ G), (H₁ : Subgroup G) ⊔ (H₂ : Subgroup G) = ⊤ := by
  sorry

end Kourovka.«21.25»
