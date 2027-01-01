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
# Semiprimes that are sums of consecutive squares

For $n\ge 0$, let $a(n)$ count the integers $1\le m\le 10^n$ for which
$m^2+(m+1)^2$ is a product of two primes, possibly equal. The corresponding
count for prime values is A392244.

*References:*
- [A400371](https://oeis.org/A400371)
- [A392244](https://oeis.org/A392244)
-/

@[expose] public section

namespace OeisA400371

open Filter

/-- Count the inputs giving a prime value (A392244). -/
def b (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter fun m ↦ (m ^ 2 + (m + 1) ^ 2).Prime).card

/-- Count the inputs giving two prime factors with multiplicity. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter fun m ↦
    (m ^ 2 + (m + 1) ^ 2).primeFactorsList.length = 2).card

@[category test, AMS 11]
theorem a_0 : a 0 = 0 ∧ b 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 4 ∧ b 1 = 6 := by decide +kernel

/--
"Conjecture: $\lim_{n\to\infty} a(n) / (\mathrm{A392244}(n) \cdot \log(\log(10^n))) = 1$."
Both logarithms are natural.
-/
@[category research open, AMS 11]
theorem semiprime_ratio :
    Tendsto (fun n : ℕ ↦ (a n : ℝ) / (b n * Real.log (Real.log (10 ^ n))))
      atTop (nhds 1) := by
  sorry

end OeisA400371
