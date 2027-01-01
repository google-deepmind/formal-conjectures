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
# Mathoverflow 415942: Existence of an explosive prime

Let $f$ act on positive square-free integers by
$f(n) = \prod p$, where the product runs over the primes $p$ such that $p \mid n$ or
$(p - 1) \mid n$. Since $n \mid f(n)$, the sequence of iterates $f^{(r)}(n)$ is weakly
increasing. The number $n$ is called explosive if this sequence is strictly increasing.

The question asks whether there is an explosive prime. The motivation is Carmichael's totient
conjecture: if $13$ and $2287$ are explosive, then that conjecture follows.

*References:*
- [mathoverflow/415942](https://mathoverflow.net/questions/415942)
-/

@[expose] public section

namespace Mathoverflow415942

/--
$f(n) = \prod p$, the product of the primes $p$ with $p \mid n$ or $(p - 1) \mid n$. Any such
prime satisfies $p \leq n + 1$, so the product ranges over the primes up to $n + 1$.
-/
def explosiveStep (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 2)).filter (fun p ↦ p.Prime ∧ (p ∣ n ∨ (p - 1) ∣ n)), p

/-- A square-free $n$ is explosive if $r \mapsto f^{(r)}(n)$ is strictly increasing. -/
def IsExplosive (n : ℕ) : Prop :=
  StrictMono fun r ↦ explosiveStep^[r] n

/-- Is there an explosive prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_415942 : ∃ p : ℕ, p.Prime ∧ IsExplosive p := by
  sorry

end Mathoverflow415942
