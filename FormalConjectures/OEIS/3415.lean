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
# Cycles of the arithmetic derivative

The *arithmetic derivative* $n'$ is the function on the natural numbers defined by $0' = 1' = 0$,
$p' = 1$ for every prime $p$, and the Leibniz rule $(mn)' = m'n + mn'$. Equivalently,
$n' = \sum_{p^e \Vert n} e \, n / p$. Its values are listed as [OEIS A003415](https://oeis.org/A003415).

*References:*
- V. Ufnarovski, B. Åhlander, *How to differentiate a number*, J. Integer Seq. **6** (2003),
  Article 03.3.4.
- [OEIS A003415](https://oeis.org/A003415), comment by Antti Karttunen (Dec 03 2026).

Ufnarovski and Åhlander (Conjecture 3) conjectured that iterating the arithmetic derivative never
returns to the starting value unless that value is already a fixed point. The fixed points are
exactly $0$ and the numbers $p^p$ for primes $p$.
-/

@[expose] public section

namespace OeisA003415

/-- The arithmetic derivative $n' = \sum_{p^e \Vert n} e \, n / p$, with $0' = 1' = 0$. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/--
**Ufnarovski–Åhlander, Conjecture 3.** The arithmetic derivative has no nontrivial cycles: if the
$k$-th iterate of $n \mapsto n'$ returns to $n$ for some $k \geq 1$, then $n' = n$.
-/
@[category research open, AMS 11]
theorem arithmetic_derivative_no_nontrivial_cycles (n k : ℕ) (hk : 0 < k)
    (h : arithDeriv^[k] n = n) : arithDeriv n = n := by
  sorry

/-- The arithmetic derivative of $6 = 2 \cdot 3$ is $3 + 2 = 5$. -/
@[category test, AMS 11]
theorem arithDeriv_six : arithDeriv 6 = 5 := by decide +kernel

/-- $4 = 2^2$ is a fixed point of the arithmetic derivative. -/
@[category test, AMS 11]
theorem arithDeriv_four : arithDeriv 4 = 4 := by decide +kernel

/-- $27 = 3^3$ is a fixed point of the arithmetic derivative. -/
@[category test, AMS 11]
theorem arithDeriv_twentyseven : arithDeriv 27 = 27 := by decide +kernel

/-- Starting from $9$, three iterations of the arithmetic derivative give $9 \mapsto 6 \mapsto 5
\mapsto 1$, so $9$ does not return to itself after three steps. -/
@[category test, AMS 11]
theorem iterate_three_nine : arithDeriv^[3] 9 = 1 := by decide +kernel

end OeisA003415

