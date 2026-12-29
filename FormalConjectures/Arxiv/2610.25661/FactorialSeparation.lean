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
# The factorial separation conjecture

The paper proves the conjecture in several cases: when the exponent $k$ is divisible by $3$ (it
then holds for $n \ge 6$), for even $k \ge 4$, when every prime factor of $m$ is at most $n + 2$,
and for exponents divisible by $5$ in the range $8 \le n \le 1100$ and for all sufficiently
large $n$.

*Reference:* [arxiv/2610.25661](https://arxiv.org/abs/2610.25661)
**The factorial separation conjecture**
by *Valmir Krasniqi*
-/

@[expose] public section

namespace Arxiv.«2610.25661»

/--
**Factorial Separation Conjecture** (Conjecture 1.1): for every $n \ge 8$ and all integers
$m, k \ge 2$, the factorial $n!$ and the perfect power $m^k$ differ by more than $n$:
$$|n! - m^k| > n.$$
-/
@[category research open, AMS 11]
theorem factorial_separation (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

end Arxiv.«2610.25661»
