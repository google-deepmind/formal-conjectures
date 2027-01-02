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
# OEIS A092789

The sequence A092789 gives the smallest prime of the form $p_n + m!$ for some $m \geq 0$,
where $p_n$ is the $n$-th prime. It is asked whether such a prime always exists:
for every prime $p$, is there an integer $m \geq 0$ such that $p + m!$ is prime?

*References:*
- [OEIS A092789](https://oeis.org/A092789)
-/

@[expose] public section

namespace OeisA092789

/-- For every prime $p$, there exists $m \geq 0$ such that $p + m!$ is prime. -/
@[category research open, AMS 11]
theorem exists_prime_add_factorial (p : ℕ) (hp : Nat.Prime p) :
    ∃ m : ℕ, Nat.Prime (p + Nat.factorial m) := by
  sorry

end OeisA092789
