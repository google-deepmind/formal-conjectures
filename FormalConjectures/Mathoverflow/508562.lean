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
# Mathoverflow 508562: Parity of Euler quotients of factors of Wagstaff numbers

For odd natural $n$, define the Euler quotient
$$E(n) = \frac{(2^{\varphi(n)} - 1) \bmod n^2}{n}.$$
For an odd prime $p$, the Wagstaff number is $W(p) = (2^p + 1)/3$.
The question asks whether, for every odd prime $p$, there is a prime factor $q$ of $W(p)$
such that $E(q)$ is odd.

*References:*
- [mathoverflow/508562](https://mathoverflow.net/questions/508562).
- Asked by [*joro*](https://mathoverflow.net/users/12481/joro).
-/

@[expose] public section

namespace Mathoverflow508562

/-- The Euler quotient $E(n) = \frac{(2^{\varphi(n)} - 1) \bmod n^2}{n}$. -/
def eulerQuotient (n : ℕ) : ℕ :=
  ((2 ^ n.totient - 1) % n ^ 2) / n

/-- The Wagstaff number $W(p) = (2^p + 1)/3$. -/
def wagstaff (p : ℕ) : ℕ :=
  (2 ^ p + 1) / 3

/-- Does the Wagstaff number of every odd prime have a prime factor whose Euler quotient
is odd? -/
@[category research open, question, AMS 11]
theorem mathoverflow_508562 :
    ∀ p : ℕ, p.Prime → Odd p →
      ∃ q : ℕ, q.Prime ∧ q ∣ wagstaff p ∧ Odd (eulerQuotient q) := by
  sorry

end Mathoverflow508562
