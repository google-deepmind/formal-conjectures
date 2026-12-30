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
# Mathoverflow 503916: Convergence to primes under an arithmetic derivative map

Let $D(n)$ be the arithmetic derivative, defined by $D(p)=1$ for primes $p$ and the Leibniz
rule $D(ab)=D(a)b+aD(b)$. For a fixed positive integer $k$, consider
$$f_k(n)=n+k\,(D(n)-1).$$
Every prime is a fixed point. The source observes experimentally that if $n>1$ and
$\gcd(n,k)=1$, then iterating $f_k$ from $n$ eventually reaches a prime, and asks whether this
is always the case.

*References:*
- [mathoverflow/503916](https://mathoverflow.net/questions/503916).
- [OEIS A003415](https://oeis.org/A003415).
- Asked by [*Augusto Santi*](https://mathoverflow.net/users/150698/augusto-santi).
-/

@[expose] public section

namespace Mathoverflow503916

/-- The arithmetic derivative $D(n)=\sum_{p^e\Vert n} e\,n/p$, with $D(0)=D(1)=0$. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- The map $f_k(n)=n+k\,(D(n)-1)$, computed in $\mathbb{Z}$. -/
def f (k : ℕ) (n : ℤ) : ℤ :=
  n + (k : ℤ) * ((arithDeriv n.toNat : ℤ) - 1)

/-- For every positive integer $k$ and every integer $n>1$ coprime to $k$, does some iterate
of $f_k$ starting at $n$ reach a prime? -/
@[category research open, question, AMS 11 37]
theorem mathoverflow_503916 :
    ∀ k n : ℕ, 0 < k → 1 < n → Nat.Coprime n k →
      ∃ t : ℕ, ∃ p : ℕ, p.Prime ∧ (f k)^[t] (n : ℤ) = (p : ℤ) := by
  sorry

end Mathoverflow503916
