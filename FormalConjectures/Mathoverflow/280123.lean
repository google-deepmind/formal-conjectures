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
# Mathoverflow 280123: Sums of positive integers giving weighted quadratic primes

For coprime positive integers $m$ and $n$, it is conjectured that there is a threshold beyond
which a positive integer $k$ can be written as $k=a+b$ with $a,b>0$ and $ma^2+nb^2$ an odd
prime if and only if $\gcd(k,m+n)=1$. The case $m=n=1$ is related to the question recorded for
OEIS A036468 about odd sums $a+b$ with $a^2+b^2$ prime.

*References:*
- [mathoverflow/280123](https://mathoverflow.net/questions/280123).
- Asked by [*Lehs*](https://mathoverflow.net/users/57255/lehs).
-/

@[expose] public section

namespace Mathoverflow280123

/-- For all coprime positive integers $m$ and $n$, there exists $N$ such that above $N$ the
sums $a+b$ of positive integers with $ma^2+nb^2$ an odd prime are exactly the integers coprime
to $m+n$. If such an $N$ exists, a least one exists by well-ordering. -/
@[category research open, AMS 11]
theorem mathoverflow_280123 :
    ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
      ∃ N : ℕ,
        {k : ℕ | N < k ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = k ∧
          (m * a ^ 2 + n * b ^ 2).Prime ∧ 2 < m * a ^ 2 + n * b ^ 2} =
        {k : ℕ | N < k ∧ Nat.Coprime k (m + n)} := by
  sorry

end Mathoverflow280123
