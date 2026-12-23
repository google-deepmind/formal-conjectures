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
# Toda primes

A Toda prime of a positive integer $n$ is an odd prime $p$ such that $4 \cdot n = (p - 1) \cdot k$
for some $k$ coprime to $p$. The paper conjectures that every positive integer has at least two Toda
primes, and gives a partial proof that every positive integer has at least one. The author checks
the conjecture computationally and relates Toda primes to denominators of Bernoulli numbers and to
a generalization of Sophie Germain primes.

*Reference:* [arxiv/2511.19744](https://arxiv.org/abs/2511.19744)
**Toda primes**
by *Stephen McKean*
-/

@[expose] public section

namespace Arxiv.«2511.19744»

/-- A Toda prime of `n` is an odd prime `p` with $4 \cdot n = (p - 1) \cdot k$ for some `k` coprime
to `p`. -/
def IsTodaPrime (n p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ k : ℕ, 4 * n = (p - 1) * k ∧ k.Coprime p

/-- Does every positive integer have at least one Toda prime? The paper gives only a partial
proof. -/
@[category research open, question, AMS 11]
theorem exists_todaPrime : ∀ n : ℕ, 0 < n → ∃ p, IsTodaPrime n p := by
  sorry

/-- **Conjecture**: every positive integer has at least two Toda primes. -/
@[category research open, AMS 11]
theorem exists_two_todaPrimes (n : ℕ) (hn : 0 < n) :
    ∃ p q, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q := by
  sorry

end Arxiv.«2511.19744»
