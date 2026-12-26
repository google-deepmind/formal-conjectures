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
# Mathoverflow 433862

Let $f_1(n)$ (respectively $f_3(n)$) be the number of natural numbers $m \le n$ whose
greatest prime factor is congruent to $1$ (respectively $3$) modulo $4$. Does this race ever
become equal or change leader? The two counts are equal for $n \le 2$ and for $n = 5$, and
$f_3(n) > f_1(n)$ for $6 \le n \le 3 \times 10^{10}$ according to the source. We therefore ask
about $n \ge 6$. Since each step changes at most one of the counts by one, a change of leader
must pass through an equality.

*References:*
- [mathoverflow/433862](https://mathoverflow.net/questions/433862), asked by user
  [*Nilotpal Kanti Sinha*](https://mathoverflow.net/users/23388/nilotpal-kanti-sinha).
-/

@[expose] public section

namespace Mathoverflow433862

/-- The number of integers $2 \le m \le n$ whose greatest prime factor is congruent to $k$
modulo $4$. -/
def count (k n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun m => m.maxPrimeFac % 4 = k)).card

/-- The initial tie at $n = 5$. -/
@[category test, AMS 11]
theorem initial_tie : count 1 5 = 1 ∧ count 3 5 = 1 := by
  decide +kernel

/-- Is there an $n \ge 6$ for which $f_1(n) = f_3(n)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_433862 : ∃ n : ℕ, 6 ≤ n ∧ count 1 n = count 3 n := by
  sorry

end Mathoverflow433862
