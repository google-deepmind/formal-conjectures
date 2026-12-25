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
# Gridgeman pairs of palindromic primes

OEIS A246488 lists, in increasing order, the members of *Gridgeman pairs*: pairs of
palindromic primes (in base $10$) with an odd number of digits that differ only in their
middle digit, the two middle digits differing by $1$. The sequence begins with
$2, 3, 181, 191, 373, 383, 787, 797, 919, 929, 10501, 10601, \dots$.
Norman T. Gridgeman conjectured that infinitely many such pairs exist.

*References:*
- [A246488](https://oeis.org/A246488)
- [Wikipedia, Palindromic prime](https://en.wikipedia.org/wiki/Palindromic_prime)
-/

@[expose] public section

namespace OeisA246488

/-- Reverse the base-ten digits of a natural number. -/
def reverse10 (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- A palindromic prime is a prime fixed by base-ten digit reversal. -/
def IsPalindromicPrime (p : ℕ) : Prop :=
  p.Prime ∧ reverse10 p = p

/--
$(p, q)$ is a Gridgeman pair if $p < q$ are palindromic primes with the same odd number $L$
of decimal digits and $q = p + 10^{(L-1)/2}$, i.e. they differ only in their middle digit,
by $1$.
-/
def IsGridgemanPair (p q : ℕ) : Prop :=
  p < q ∧ IsPalindromicPrime p ∧ IsPalindromicPrime q ∧
    (Nat.digits 10 p).length = (Nat.digits 10 q).length ∧
    Odd (Nat.digits 10 p).length ∧
    q = p + 10 ^ ((Nat.digits 10 p).length / 2)

/-- $2$ is a palindromic prime. -/
@[category test, AMS 11]
theorem two_palindromic : IsPalindromicPrime 2 := by
  norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits]

/-- $181$ is a palindromic prime. -/
@[category test, AMS 11]
theorem one_eight_one_palindromic : IsPalindromicPrime 181 := by
  norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits]

/-- $(2, 3)$ is a Gridgeman pair. -/
@[category test, AMS 11]
theorem pair_two_three : IsGridgemanPair 2 3 := by
  refine ⟨by norm_num, by norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits],
    by norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits], ?_, ?_, ?_⟩ <;> decide

/-- $(181, 191)$ is a Gridgeman pair. -/
@[category test, AMS 11]
theorem pair_181_191 : IsGridgemanPair 181 191 := by
  refine ⟨by norm_num, by norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits],
    by norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits], ?_, ?_, ?_⟩ <;> decide

/-- $(373, 383)$ is a Gridgeman pair. -/
@[category test, AMS 11]
theorem pair_373_383 : IsGridgemanPair 373 383 := by
  refine ⟨by norm_num, by norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits],
    by norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits], ?_, ?_, ?_⟩ <;> decide

/-- $(10501, 10601)$ is a Gridgeman pair. -/
@[category test, AMS 11]
theorem pair_10501_10601 : IsGridgemanPair 10501 10601 := by
  refine ⟨by norm_num, by norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits],
    by norm_num [IsPalindromicPrime, reverse10, Nat.ofDigits], ?_, ?_, ?_⟩ <;> decide

/-- $(11, 13)$ is not a Gridgeman pair: $11$ and $13$ have an even number of digits. -/
@[category test, AMS 11]
theorem not_pair_eleven_thirteen : ¬ IsGridgemanPair 11 13 := by
  rintro ⟨-, -, -, -, hodd, -⟩
  revert hodd
  decide

/--
Gridgeman's conjecture: there are infinitely many Gridgeman pairs of palindromic primes.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | ∃ q : ℕ, IsGridgemanPair p q} := by
  sorry

end OeisA246488
