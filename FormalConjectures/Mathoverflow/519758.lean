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
# Mathoverflow 519758

Let $k$ be a prime number and let $n > 1$ be an integer. It is conjectured that $n$ is prime if and
only if $(n - \varphi(n))^k \equiv 1 \pmod{n \cdot \varphi(n)}$, where $\varphi$ is Euler's totient
function. This has been numerically verified for composite $n \leq 10^{12}$. The hypothesis that
$k$ is prime is essential.

*References:*
- [mathoverflow/519758](https://mathoverflow.net/questions/519758), asked by user
  [*MaximkaRpeka123*](https://mathoverflow.net/users/561042/maximkarpeka123).
-/

@[expose] public section

namespace Mathoverflow519758

/--
Let $k$ be a prime number and $n > 1$. Then $n$ is prime if and only if
$(n - \varphi(n))^k \equiv 1 \pmod{n \cdot \varphi(n)}$.
-/
@[category research open, AMS 11]
theorem mathoverflow_519758 (k n : ℕ) (hk : k.Prime) (hn : 1 < n) :
    n.Prime ↔ (n - Nat.totient n) ^ k ≡ 1 [MOD (n * Nat.totient n)] := by
  sorry

@[category test, AMS 11]
theorem example_seven_two :
    (7 - Nat.totient 7) ^ 2 ≡ 1 [MOD (7 * Nat.totient 7)] := by
  -- n = 7, k = 2. 7 is prime, totient 7 = 6.
  -- (7 - 6)^2 = 1^2 = 1.
  -- 7 * 6 = 42.
  -- 1 ≡ 1 [MOD 42].
  norm_num [Nat.totient]
  exact Nat.ModEq.refl 1

end Mathoverflow519758
