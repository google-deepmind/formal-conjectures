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
# Primes of the form $2^k + 3$

OEIS A057733 lists the primes of the form $2^k + 3$, beginning with
$5, 7, 11, 19, 67, 131, 4099, \dots$. It is an open question whether there are infinitely many
primes of this form.

*References:*
- [A057733](https://oeis.org/A057733)
- [MathOverflow question 5323](https://mathoverflow.net/q/5323)
-/

@[expose] public section

namespace OeisA57733

@[category test, AMS 11]
theorem five_mem : Nat.Prime (2 ^ 1 + 3) := by
  norm_num

@[category test, AMS 11]
theorem seven_mem : Nat.Prime (2 ^ 2 + 3) := by
  norm_num

@[category test, AMS 11]
theorem eleven_mem : Nat.Prime (2 ^ 3 + 3) := by
  norm_num

@[category test, AMS 11]
theorem nineteen_mem : Nat.Prime (2 ^ 4 + 3) := by
  norm_num

/--
Conjecture: there are infinitely many primes of the form $2^k + 3$.
See [MathOverflow question 5323](https://mathoverflow.net/q/5323).
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = 2 ^ k + 3} := by
  sorry

end OeisA57733
