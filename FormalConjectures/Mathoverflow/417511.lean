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
# Mathoverflow 417511: Record values of Euler's totient function

Let $\varphi$ be Euler's totient function. The conjecture states that if $n \ge 2$ and
$\varphi(m) < \varphi(n)$ for every positive integer $m < n$, then $n$ is prime.
The case $n = 1$ is excluded: the hypothesis holds vacuously there, but $1$ is not prime.
Comments on the source relate this conjecture to Andrica's conjecture on prime gaps.

*References:*
- [mathoverflow/417511](https://mathoverflow.net/questions/417511)
-/

@[expose] public section

namespace Mathoverflow417511

/-- If $n \ge 2$ and $\varphi(m) < \varphi(n)$ for all positive $m < n$, then $n$ is prime. -/
@[category research open, AMS 11]
theorem mathoverflow_417511 :
    ∀ n : ℕ, 2 ≤ n → (∀ m : ℕ, 0 < m → m < n → Nat.totient m < Nat.totient n) → n.Prime := by
  sorry

/-- The composite number $4$ is not a counterexample, since $\varphi(3) = \varphi(4)$. -/
@[category test, AMS 11]
theorem mathoverflow_417511.test_four : Nat.totient 3 = Nat.totient 4 := by
  decide

end Mathoverflow417511
