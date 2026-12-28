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
# Mathoverflow 519838

Are there infinitely many primes $p$ such that $2$ is a primitive root modulo $p$ and $p$ is
not a Wieferich prime, that is, $2^{p-1}\not\equiv 1\pmod{p^2}$?

*References:*
- [mathoverflow/519838](https://mathoverflow.net/questions/519838), asked by user
  [*Euro Vidal Sampaio*](https://mathoverflow.net/users/547394/euro-vidal-sampaio).
-/

@[expose] public section

namespace Mathoverflow519838

/-- Are there infinitely many primes modulo which $2$ is a primitive root and which are not
Wieferich primes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519838 :
    {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧ ¬ IsWieferichPrime p}.Infinite := by
  sorry

/-- The prime $3$ is not a Wieferich prime. -/
@[category test, AMS 11]
theorem mathoverflow_519838.test_three : ¬ IsWieferichPrime 3 := by
  decide

end Mathoverflow519838
