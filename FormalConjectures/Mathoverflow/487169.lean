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
# Mathoverflow 487169: Periods of continuants modulo a positive integer

Let $a(0) = 0$, $a(1) = 1$ and $a(n) = (n-1) a(n-1) + a(n-2)$ for $n \ge 2$. This is OEIS
A001040; $a(n)$ is the numerator of the continued fraction $[1, 2, \ldots, n-1]$.

*References:*
- [mathoverflow/487169](https://mathoverflow.net/questions/487169).
- Asked by [*joro*](https://mathoverflow.net/users/12481/joro).
- [OEIS A001040](https://oeis.org/A001040).
-/

@[expose] public section

namespace Mathoverflow487169

/-- The sequence A001040. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (n + 1) * a (n + 1) + a n

/-- For every positive integer $N$, the least period of $a(n)$ modulo $N$ is $N$ or $2N$. -/
@[category research open, AMS 11]
theorem mathoverflow_487169 : ∀ N : ℕ, 0 < N →
    IsLeast {p : ℕ | 0 < p ∧ Function.Periodic (fun n => a n % N) p} N ∨
    IsLeast {p : ℕ | 0 < p ∧ Function.Periodic (fun n => a n % N) p} (2 * N) := by
  sorry

/-- For every odd positive integer $N$, the least period of $a(2n)$ modulo $N$ is $N$. -/
@[category research open, AMS 11]
theorem mathoverflow_487169.variants.even_indices : ∀ N : ℕ, 0 < N → Odd N →
    IsLeast {p : ℕ | 0 < p ∧ Function.Periodic (fun n => a (2 * n) % N) p} N := by
  sorry

@[category test, AMS 11]
theorem initial_terms : (List.range 8).map a = [0, 1, 1, 3, 10, 43, 225, 1393] := by
  decide

end Mathoverflow487169
