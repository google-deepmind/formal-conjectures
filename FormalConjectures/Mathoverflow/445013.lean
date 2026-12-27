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
# Mathoverflow 445013: A recurrence for OEIS A284005

The sequence OEIS A284005 is defined by $a(0)=1$ and
$a(n)=(1+\operatorname{wt}(n))a(\lfloor n/2\rfloor)$ for $n>0$, where $\operatorname{wt}(n)$
is the number of ones in the binary expansion of $n$. The question conjectures another
recurrence for this sequence in terms of its binary digits.

*References:*
- [mathoverflow/445013](https://mathoverflow.net/questions/445013).
- [OEIS A284005](https://oeis.org/A284005).
-/

@[expose] public section

namespace Mathoverflow445013

/-- The binary weight $\operatorname{wt}(n)$, the number of ones in the binary expansion of $n$. -/
def wt (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- OEIS A284005: $a(0)=1$ and $a(n)=(1+\operatorname{wt}(n))a(\lfloor n/2\rfloor)$ for $n>0$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else (1 + wt n) * a (n / 2)
termination_by n
decreasing_by omega

/-- The distance $f(n)=n-2^{\lfloor\log_2 n\rfloor}$ from $n$ to the largest power of $2$
that is at most $n$. -/
def f (n : ℕ) : ℕ :=
  n - 2 ^ Nat.log 2 n

/-- The bit $T(n,k)=\lfloor n/2^k\rfloor\bmod 2$ of $n$. -/
def T (n k : ℕ) : ℕ :=
  (n / 2 ^ k) % 2

/-- For every $n>1$,
$a(n)=2a(f(n))+\sum_{k=0}^{\lfloor\log_2 n\rfloor-1}a\left(f(n)+2^k(1-T(n,k))\right)$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_445013 :
    ∀ n : ℕ, 1 < n →
      a n = 2 * a (f n) +
        ∑ k ∈ Finset.range (Nat.log 2 n), a (f n + 2 ^ k * (1 - T n k)) := by
  sorry

end Mathoverflow445013
