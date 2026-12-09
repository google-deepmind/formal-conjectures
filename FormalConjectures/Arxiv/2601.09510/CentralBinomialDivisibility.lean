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
# Divisibility of central binomial coefficients by `4` or `9`

It is an open question whether every central binomial coefficient $\binom{2n}{n}$ with $n > 256$ is
divisible by $4$ or by $9$. The exceptional exponents up to $3000$ are
$n = 1, 2, 4, 64, 256$, where $\binom{2n}{n}$ is divisible by neither; the largest of them is
$2^8$, which is why $256$ appears as the threshold.

Holdum, Klausen and Rasmussen [HKR26] restate the problem and prove that for every odd $m$ the set
of $k$ for which $m$ does not divide $\binom{2^{k+1}}{2^k}$ has asymptotic density zero. That
density statement is not formalised here; only the open question is recorded.

## References

* [HKR26] Holdum, Klausen and Rasmussen, *Central binomial coefficients and divisibility*,
  arXiv:2601.09510.
-/

@[expose] public section

namespace CentralBinomialDivisibility

/-- **Divisibility of central binomial coefficients by `4` or `9`**: it is conjectured that for
every `n > 256` the central binomial coefficient `(2 * n).choose n` is divisible by `4` or by `9`.
The bound is sharp for the exceptions below `256`, the largest of which is `n = 256` itself. -/
@[category research open, AMS 5 11]
theorem centralBinom_dvd_four_or_nine (n : ℕ) (hn : 256 < n) :
    4 ∣ (2 * n).choose n ∨ 9 ∣ (2 * n).choose n := by
  sorry

end CentralBinomialDivisibility
