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
# Primes with Pythagorean sums of prime factors

Let $s(m)$ be the sum of the prime factors of $m$ counted with multiplicity.
The sequence lists the primes $p$ for which $s(p-1)^2+s(p+1)^2$ is a square.

*References:*
- [A394435](https://oeis.org/A394435)
-/

@[expose] public section

namespace OeisA394435

/-- Membership in the sequence, including $p=2$ where $s(1)=0$. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ IsSquare ((p - 1).primeFactorsList.sum ^ 2 + (p + 1).primeFactorsList.sum ^ 2)

@[category test, AMS 11]
theorem a_1 : A 2 := by
  unfold A
  constructor <;> norm_num [Nat.primeFactorsList]

@[category test, AMS 11]
theorem a_2 : A 4271 := by
  unfold A
  constructor <;> norm_num [Nat.primeFactorsList]

@[category test, AMS 11]
theorem a_3 : A 4591 := by
  unfold A
  constructor <;> norm_num [Nat.primeFactorsList]

@[category test, AMS 11]
theorem a_4 : A 7151 := by
  unfold A
  constructor <;> norm_num [Nat.primeFactorsList]

@[category test, AMS 11]
theorem a_5 : A 10973 := by
  unfold A
  constructor <;> norm_num [Nat.primeFactorsList]

/--
"Conjecture: this sequence is infinite (empirical observation; no proof is known)."
-/
@[category research open, AMS 11]
theorem infinite_primes : Set.Infinite {p | A p} := by
  sorry

end OeisA394435
