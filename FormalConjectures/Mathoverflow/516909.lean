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
# Mathoverflow 516909

A prime $p$ is a Mirimanoff prime if $3^{p-1} \equiv 1 \pmod{p^2}$. The only known Mirimanoff
primes are $11$ and $1006003$, and both satisfy $v_p(3^{p-1} - 1) = 2$. Can a prime $p$ satisfy
the stronger congruence $3^{p-1} \equiv 1 \pmod{p^3}$?

*References:*
- [mathoverflow/516909](https://mathoverflow.net/questions/516909)
- [OEIS A014127](https://oeis.org/A014127) (Mirimanoff primes)
-/

@[expose] public section

namespace Mathoverflow516909

/-- Some prime $p$ satisfies $3^{p-1} \equiv 1 \pmod{p^3}$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_516909 : ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ 3 ^ (p - 1) - 1 := by
  sorry

/-- $11$ is a Mirimanoff prime: $3^{10} \equiv 1 \pmod{11^2}$. -/
@[category test, AMS 11]
theorem mirimanoff_eleven : 11 ^ 2 ∣ 3 ^ (11 - 1) - 1 := by decide

/-- $11$ does not satisfy the stronger congruence modulo $11^3$. -/
@[category test, AMS 11]
theorem not_cube_eleven : ¬ 11 ^ 3 ∣ 3 ^ (11 - 1) - 1 := by decide

end Mathoverflow516909
