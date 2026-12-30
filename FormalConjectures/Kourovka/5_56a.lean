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
# Conjecture 5.56(a)

by J. Wiegold

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 5.56(a).
-/

@[expose] public section

namespace Kourovka.«5.56a»

/--
Let $p$ be a prime greater than 3. Is it true that every finite group of exponent $p$ can be
embedded in the commutator subgroup of a finite group of exponent $p$?

An embedding of $G$ in the commutator subgroup of $K$ is an injective homomorphism from $G$ to
$K$ whose image lies in the commutator subgroup of $K$.
-/
@[category research open, question, AMS 20]
theorem kourovka_5_56a :
    ∀ p : ℕ, p.Prime → 3 < p →
      ∀ (G : Type) (_ : Group G), Finite G → Monoid.exponent G = p →
        ∃ (K : Type) (_ : Group K) (f : G →* K), Finite K ∧ Monoid.exponent K = p ∧
          Function.Injective f ∧ ∀ g : G, f g ∈ commutator K := by
  sorry

end Kourovka.«5.56a»
