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
# Mathoverflow 229878: Primes one more than an integer with prime factors in a fixed finite set

This file asks whether there exists a finite set of primes $P$ such that infinitely many
tuples of nonnegative exponents make
$$2^{m_0}\prod_{p\in P}p^{m_p}+1$$
prime. The case of $P=\{3\}$ is the Pierpont prime conjecture, which asks whether there are
infinitely many primes of the form $2^a3^b+1$.

*References:*
- [mathoverflow/229878](https://mathoverflow.net/questions/229878).
- [Wikipedia, Pierpont prime](https://en.wikipedia.org/wiki/Pierpont_prime).
- Asked by [*Ferra*](https://mathoverflow.net/users/36370/ferra).
-/

@[expose] public section

namespace Mathoverflow229878

/-- Is there a finite set of primes $P$ such that infinitely many tuples of nonnegative
exponents $(m_0,(m_p)_{p\in P})$ make $2^{m_0}\prod_{p\in P}p^{m_p}+1$ prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_229878 :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      {e : ℕ × (P → ℕ) |
        Nat.Prime (2 ^ e.1 * (∏ p : P, (p : ℕ) ^ e.2 p) + 1)}.Infinite := by
  sorry

end Mathoverflow229878
