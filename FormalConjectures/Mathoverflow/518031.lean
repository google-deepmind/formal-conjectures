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
# Mathoverflow 518031

Let $P,Q\in\mathbb{Z}[x]$ and let $\|P\|$ be the sum of the absolute values of the coefficients
of $P$. Suppose that $P(n)$ divides $Q(n)$ for every integer
$n\in[0,(\deg P+1)\|P\|+(\deg Q+1)\|Q\|]$. Does $P$ divide $Q$ in $\mathbb{Q}[x]$?

It is classical that $P$ divides $Q$ in $\mathbb{Q}[x]$ if $P(n)$ divides $Q(n)$ for infinitely
many integers $n$. The smaller bound $\|P\|+\|Q\|$ is not sufficient, as shown by $P=x+2$ and
$Q=x^{14}-x^2$.

*References:*
- [mathoverflow/518031](https://mathoverflow.net/questions/518031), asked by user
  [*Dattier*](https://mathoverflow.net/users/110301/dattier).
-/

@[expose] public section

namespace Mathoverflow518031

open Polynomial

/-- The sum of the absolute values of the coefficients of an integer polynomial. -/
def coeffNorm (P : ℤ[X]) : ℕ :=
  ∑ i ∈ P.support, (P.coeff i).natAbs

/-- If $P(n)$ divides $Q(n)$ for all integers $n$ from $0$ to
$(\deg P+1)\|P\|+(\deg Q+1)\|Q\|$, does $P$ divide $Q$ in $\mathbb{Q}[x]$?
We take $P$ nonzero, since the degree of the zero polynomial is conventionally $-\infty$.
In Lean, as in the source, $0$ divides an integer $m$ if and only if $m=0$. -/
@[category research open, question, AMS 11 12]
theorem mathoverflow_518031 :
    ∀ P Q : ℤ[X], P ≠ 0 →
      (∀ n : ℕ,
        n ≤ (P.natDegree + 1) * coeffNorm P + (Q.natDegree + 1) * coeffNorm Q →
        P.eval (n : ℤ) ∣ Q.eval (n : ℤ)) →
      P.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := by
  sorry

/-- The coefficient norm of $X$ is $1$. -/
@[category test, AMS 11 12]
theorem mathoverflow_518031.test_norm : coeffNorm (X : ℤ[X]) = 1 := by
  simp [coeffNorm, Polynomial.support_X]

end Mathoverflow518031
