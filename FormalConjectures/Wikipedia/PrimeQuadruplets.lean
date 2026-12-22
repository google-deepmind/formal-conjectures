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
# Prime Quadruplet Conjecture

*Reference:* [Wikipedia: Prime quadruplet](https://en.wikipedia.org/wiki/Prime_quadruplet)

A *prime quadruplet* is a set of four primes of the form $(p, p + 2, p + 6, p + 8)$. It is an open
question whether there are infinitely many prime quadruplets. The first Hardy–Littlewood conjecture
(`HardyLittlewood.first_hardy_littlewood_conjecture`) predicts that the number of prime quadruplets
with $p \le n$ is asymptotically $C \int_2^n dt / (\log t)^4$ for an explicit constant $C > 0$.
-/

@[expose] public section

namespace PrimeQuadruplets

/-- `p` starts a prime quadruplet if `p`, `p + 2`, `p + 6` and `p + 8` are all prime. -/
def IsPrimeQuadruplet (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime

/--
**Prime quadruplet conjecture.** Are there infinitely many primes $p$ such that
$p$, $p + 2$, $p + 6$ and $p + 8$ are all prime?
-/
@[category research open, question, AMS 11]
theorem prime_quadruplets : {p : ℕ | IsPrimeQuadruplet p}.Infinite := by
  sorry

/-- $(5, 7, 11, 13)$ is a prime quadruplet. -/
@[category test, AMS 11]
theorem isPrimeQuadruplet_five : IsPrimeQuadruplet 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $(11, 13, 17, 19)$ is a prime quadruplet. -/
@[category test, AMS 11]
theorem isPrimeQuadruplet_eleven : IsPrimeQuadruplet 11 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $7$ does not start a prime quadruplet, since $7 + 2 = 9$ is composite. -/
@[category test, AMS 11]
theorem not_isPrimeQuadruplet_seven : ¬ IsPrimeQuadruplet 7 := by
  rintro ⟨-, h, -, -⟩
  norm_num at h

end PrimeQuadruplets
