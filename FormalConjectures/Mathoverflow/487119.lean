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
# Mathoverflow 487119: A gcd-based primality test for OEIS A174734

OEIS A174734 consists of the primes $k$ such that $2k-1$ and $3k-2$ are also prime.
The question conjectures a characterization of its odd terms using an iterated gcd process.
The literal statement fails for even values such as $k=2,4,16,64$, for which $b(k)=k$.
The checking program in the question restricts both sides to odd integers, and we formalize
that intended restriction.

*References:*
- [mathoverflow/487119](https://mathoverflow.net/questions/487119).
- [OEIS A174734](https://oeis.org/A174734).
-/

@[expose] public section

namespace Mathoverflow487119

/-- The pair $(A,B)$ after $t$ simultaneous iterations, starting from $(A,B)=(n,1)$.
The iteration with index $i=t+1$ sets
$A:=A+\gcd(A+B,A-n+i)$ and $B:=B+\gcd(A+n-i,B+i-1)$, using the old values on both
right-hand sides. -/
def state (n : ℕ) : ℕ → ℤ × ℤ
  | 0 => ((n : ℤ), 1)
  | t + 1 =>
    let (A, B) := state n t
    let i : ℤ := (t : ℤ) + 1
    (A + (Int.gcd (A + B) (A - n + i) : ℤ),
      B + (Int.gcd (A + n - i) (B + i - 1) : ℤ))

/-- The value of $B$ after $n-1$ iterations. -/
def b (n : ℕ) : ℤ :=
  (state n (n - 1)).2

/-- For every odd natural number $k$, the numbers $k$, $2k-1$ and $3k-2$ are all prime if and
only if $k\ne 1$, $k\ne 5$ and $b(k)=k$. -/
@[category research open, AMS 11]
theorem mathoverflow_487119 :
    ∀ k : ℕ, Odd k →
      ((k.Prime ∧ Nat.Prime (2 * k - 1) ∧ Nat.Prime (3 * k - 2)) ↔
        (k ≠ 1 ∧ k ≠ 5 ∧ b k = (k : ℤ))) := by
  sorry

end Mathoverflow487119
