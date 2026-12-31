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
# Mathoverflow 153426

Let $r > 1$ be a rational number that is not an integer. Does the sequence
$\lfloor r \rfloor, \lfloor r^2 \rfloor, \lfloor r^3 \rfloor, \ldots$ always contain infinitely
many primes?

*References:*
- [mathoverflow/153426](https://mathoverflow.net/questions/153426), asked by user
  [*Joseph O'Rourke*](https://mathoverflow.net/users/6094/joseph-orourke).
- [OEIS A067904](https://oeis.org/A067904): primes of the form $\lfloor (3/2)^k \rfloor$.
-/

@[expose] public section

namespace Mathoverflow153426

/-- For every non-integral rational $r > 1$, are infinitely many of the numbers
$\lfloor r^n \rfloor$, for $n \ge 1$, prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_153426 :
    ∀ r : ℚ, 1 < r → r.den ≠ 1 →
      {n : ℕ | 1 ≤ n ∧ (⌊(r : ℝ) ^ n⌋₊).Prime}.Infinite := by
  sorry

end Mathoverflow153426
