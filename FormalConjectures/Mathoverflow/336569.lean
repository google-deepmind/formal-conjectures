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
# Mathoverflow 336569: Zeroes of a Möbius sum weighted by greatest common divisors

Let $\mu$ be the Möbius function. This file asks whether there are infinitely many positive
integers $n$ for which $\sum_{r=1}^{n-1} \mu(r)\gcd(n,r) = 0$.

*References:*
- [mathoverflow/336569](https://mathoverflow.net/questions/336569).
- Asked by [*Nilotpal Kanti Sinha*](https://mathoverflow.net/users/23388/nilotpal-kanti-sinha).
-/

@[expose] public section

namespace Mathoverflow336569

/-- Are there infinitely many positive integers $n$ such that
$\sum_{r=1}^{n-1} \mu(r)\gcd(n,r) = 0$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_336569 :
    {n : ℕ | 0 < n ∧
      ∑ r ∈ Finset.Ico 1 n,
        ArithmeticFunction.moebius r * (Nat.gcd n r : ℤ) = 0}.Infinite := by
  sorry

end Mathoverflow336569
