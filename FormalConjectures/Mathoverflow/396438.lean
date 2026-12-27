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
# Mathoverflow 396438: Recurrence of every positive integer in a family of recursive sequences

For each $i\ge 1$, let $a_i(1)=1$, and for $n>1$ let $a_i(n)=a_i(n-1)/(i+1)$ if $i+1$ divides
$a_i(n-1)$, and $a_i(n)=n-a_i(n-1)$ otherwise. This file asks whether, for every $i\ge 1$,
every positive integer occurs infinitely often in the sequence $a_i$.

*References:*
- [mathoverflow/396438](https://mathoverflow.net/questions/396438).
- [OEIS A345877](https://oeis.org/A345877).
- [OEIS A345886](https://oeis.org/A345886).
- Asked by [*Alkan*](https://mathoverflow.net/users/161528/alkan).
-/

@[expose] public section

namespace Mathoverflow396438

/-- The recursive sequence $a_i$, defined over the integers. The value at $0$ is unused. -/
def a (i : ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    if n = 0 then 1
    else if ((i + 1 : ℕ) : ℤ) ∣ a i n then a i n / ((i + 1 : ℕ) : ℤ)
    else ((n + 1 : ℕ) : ℤ) - a i n

/-- For every $i\ge 1$, does the sequence $a_i$ take every positive integer value infinitely
often? -/
@[category research open, question, AMS 11]
theorem mathoverflow_396438 :
    ∀ i : ℕ, 1 ≤ i → ∀ m : ℤ, 0 < m →
      {n : ℕ | 1 ≤ n ∧ a i n = m}.Infinite := by
  sorry

end Mathoverflow396438
