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
# Mathoverflow 508114: Sum of two prime powers equals a third

Are there infinitely many primitive solutions to $x + y = z$ where $x$, $y$, and $z$ are all
prime powers? A prime power is $p^k$ with $p$ prime and $k \ge 1$, so primes themselves are
included. Without the primitivity condition, the solutions $2^a + 2^a = 2^{a+1}$ give infinitely
many examples.

*References:*
- [mathoverflow/508114](https://mathoverflow.net/questions/508114).
- Asked by [*Euro Vidal Sampaio*](https://mathoverflow.net/users/547394/euro-vidal-sampaio).
-/

@[expose] public section

namespace Mathoverflow508114

/-- Are there infinitely many triples of prime powers $(x, y, z)$ with $x + y = z$ and
$\gcd(x, y, z) = 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_508114 :
    {t : ℕ × ℕ × ℕ | IsPrimePow t.1 ∧ IsPrimePow t.2.1 ∧ IsPrimePow t.2.2 ∧
      t.1 + t.2.1 = t.2.2 ∧ Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1}.Infinite := by
  sorry

end Mathoverflow508114
