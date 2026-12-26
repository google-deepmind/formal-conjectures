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
# Mathoverflow 418213

For an integer $n \ge 2$, define $a(0, n) = n$ and
$$a(m, n) = a(m - 1, n) + \gcd\bigl(a(m - 1, n), n - m\bigr) \qquad (1 \le m < n).$$
The author conjectures that $a(n - 1, n)$ is prime for every $n \ge 2$.
The first values, for $n = 2, 3, 4, \dots$, are $3, 5, 7, 11, 11, 13, 17, \dots$.

*References:*
- [mathoverflow/418213](https://mathoverflow.net/questions/418213).
- [A375345](https://oeis.org/A375345)
-/

@[expose] public section

namespace Mathoverflow418213

/-- The recurrence $a(0, n) = n$ and
$a(m + 1, n) = a(m, n) + \gcd(a(m, n), n - (m + 1))$. -/
def a : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => a m n + Nat.gcd (a m n) (n - (m + 1))

/-- For every integer $n \ge 2$, the value $a(n - 1, n)$ is prime. -/
@[category research open, AMS 11]
theorem mathoverflow_418213 : ∀ n : ℕ, 2 ≤ n → (a (n - 1) n).Prime := by
  sorry

/-- The values for $n = 2, \dots, 10$. -/
@[category test, AMS 11]
theorem mathoverflow_418213.test_initial :
    (List.range 9).map (fun k => a (k + 1) (k + 2)) = [3, 5, 7, 11, 11, 13, 17, 17, 19] := by
  decide

end Mathoverflow418213
