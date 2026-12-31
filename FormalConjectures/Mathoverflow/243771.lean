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
# Mathoverflow 243771

The author conjectures that for every prime $p > 5$ there exist a prime $q < p$ and an integer
$m$ with $2 < m < p$ such that $q \equiv m! \pmod p$.

The same post states a second conjecture: for every prime $p$ there exist a prime $q < p^2$ and
an integer $m$ with $2 < m < p^2$ such that $q \equiv m! \pmod{p^2}$. This second conjecture is
known to hold: for odd $p$, one can take $q = p$ and $m = 2p - 1$, using Wilson's theorem.
Only the first conjecture is stated here.

*References:*
- [mathoverflow/243771](https://mathoverflow.net/questions/243771), asked by user
  [*Lehs*](https://mathoverflow.net/users/57255/lehs).
-/

@[expose] public section

namespace Mathoverflow243771

/-- For every prime $p > 5$, some prime $q < p$ is congruent to $m!$ modulo $p$ for some
integer $m$ with $2 < m < p$. -/
@[category research open, AMS 11]
theorem mathoverflow_243771 :
    ∀ p : ℕ, p.Prime → 5 < p →
      ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p] := by
  sorry

/-- For $p = 7$, the prime $3$ is congruent to $4! = 24$ modulo $7$. -/
@[category test, AMS 11]
theorem mathoverflow_243771.test_seven : 3 ≡ Nat.factorial 4 [MOD 7] := by
  decide

end Mathoverflow243771
