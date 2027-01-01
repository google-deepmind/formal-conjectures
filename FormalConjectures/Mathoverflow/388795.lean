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
# Mathoverflow 388795: A second Hardy-Littlewood analogue for primes of the form $(n^2-n+4)/2$

Let $f(n) = (n^2-n+4)/2$ for positive integers $n$. For positive integers $a < b$, let
$C(a,b)$ be the number of primes of the form $f(n)$ lying between $f(a)$ and $f(b)$, inclusive.
This file asks whether $C(a,b) < C(1,b-a+1)+1$ for all such $a$ and $b$.

*References:*
- [mathoverflow/388795](https://mathoverflow.net/questions/388795).
- [OEIS A055472](https://oeis.org/A055472).
- Asked by [*mick*](https://mathoverflow.net/users/80790/mick).
-/

@[expose] public section

namespace Mathoverflow388795

/-- The integer $f(n) = (n^2-n+4)/2$. -/
def f (n : ℕ) : ℕ :=
  (n ^ 2 - n + 4) / 2

/-- The number of prime values $f(n)$ with $a \le n \le b$. For positive indices, $f$ is
strictly increasing, so these are exactly the primes of the form $f(n)$ between $f(a)$ and
$f(b)$. -/
def C (a b : ℕ) : ℕ :=
  ((Finset.Icc a b).filter fun n => (f n).Prime).card

/-- Is $C(a,b) < C(1,b-a+1)+1$ for all positive integers $a < b$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_388795 :
    ∀ a b : ℕ, 0 < a → a < b → C a b < C 1 (b - a + 1) + 1 := by
  sorry

end Mathoverflow388795
