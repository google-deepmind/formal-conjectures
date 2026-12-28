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
# Mathoverflow 466144: Odd numbers as sums of three primes in $(n/6, n/2)$

Is there an $N$ such that every odd number $n > N$ can be written as $n = p_1 + p_2 + p_3$
with primes $p_i$ satisfying
$$\frac{n}{6} < p_i < \frac{n}{2}?$$

Helfgott proved that every odd number greater than $5$ is a sum of three primes.
Matomäki, Maynard and Shao studied Vinogradov's theorem with almost equal summands.
A comment on the question says that Helfgott's proof can probably be rewritten to give
such a restricted representation, but that this has not been carried out, and the
constraint prevents making one prime much smaller than the other two.

The question also asks whether an effective bound is known, and notes that $N = 6$ has been
identified as a potential bound that works on an experimental basis. The main statement records
this concrete threshold: every odd $n > 6$ is such a sum. The mere existence of some $N$ is
ineffective, and follows from the work of Matomäki, Maynard and Shao; it is recorded as a
solved variant.

*References:*
- [mathoverflow/466144](https://mathoverflow.net/questions/466144).
-/

@[expose] public section

namespace Mathoverflow466144

/--
Is every odd $n > 6$ a sum of three primes, each strictly between $n/6$ and $n/2$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_466144 :
    ∀ n : ℕ, 6 < n → Odd n →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ n = p₁ + p₂ + p₃ ∧
        (n : ℝ) / 6 < p₁ ∧ (p₁ : ℝ) < (n : ℝ) / 2 ∧
        (n : ℝ) / 6 < p₂ ∧ (p₂ : ℝ) < (n : ℝ) / 2 ∧
        (n : ℝ) / 6 < p₃ ∧ (p₃ : ℝ) < (n : ℝ) / 2 := by
  sorry

/--
Is there an $N$ such that every odd $n > N$ is a sum of three primes, each strictly
between $n/6$ and $n/2$?

This ineffective existence statement follows from Matomäki, Maynard and Shao,
*Vinogradov's theorem with almost equal summands* (2017).
-/
@[category research solved, question, AMS 11]
theorem mathoverflow_466144.variants.ineffective :
    ∃ N : ℕ, ∀ n : ℕ, N < n → Odd n →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ n = p₁ + p₂ + p₃ ∧
        (n : ℝ) / 6 < p₁ ∧ (p₁ : ℝ) < (n : ℝ) / 2 ∧
        (n : ℝ) / 6 < p₂ ∧ (p₂ : ℝ) < (n : ℝ) / 2 ∧
        (n : ℝ) / 6 < p₃ ∧ (p₃ : ℝ) < (n : ℝ) / 2 := by
  sorry

end Mathoverflow466144
