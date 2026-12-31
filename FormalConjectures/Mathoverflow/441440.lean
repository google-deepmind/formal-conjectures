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
# Mathoverflow 441440: Twin primes in residue classes

For an odd prime $p$, the condition $4 \mid p + 1$ means $p \equiv 3 \pmod 4$. More generally,
one can ask whether twin primes occur infinitely often in every residue class $a \pmod m$ for
which both $a$ and $a + 2$ are coprime to $m$, assuming the twin prime conjecture.

*References:*
- [mathoverflow/441440](https://mathoverflow.net/questions/441440).
- Asked by [*Jon Aycock*](https://mathoverflow.net/users/141571/jon-aycock).
-/

@[expose] public section

namespace Mathoverflow441440

/-- Are there infinitely many twin primes $p$ and $p + 2$ such that $p + 1$ is divisible
by $4$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_441440 :
    {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1}.Infinite := by
  sorry

/-- Assuming that there are infinitely many twin primes, is it true that for every modulus
$m > 0$ and every residue $a$ with $\gcd(a, m) = \gcd(a + 2, m) = 1$, there are infinitely many
twin primes $p$ and $p + 2$ with $p \equiv a \pmod m$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_441440.variants.conditional :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite →
      ∀ m a : ℕ, 0 < m → Nat.Coprime a m → Nat.Coprime (a + 2) m →
        {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ p ≡ a [MOD m]}.Infinite := by
  sorry

end Mathoverflow441440
