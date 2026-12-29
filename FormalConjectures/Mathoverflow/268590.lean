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
# Mathoverflow 268590: Palindromes in more than 3 consecutive bases

A number is nontrivially palindromic in base $b$ if its base-$b$ expansion has more than one
digit and reads the same forwards and backwards. A $k$-palindrome is a number that is
nontrivially palindromic in $k$ consecutive bases.

Can a natural number be nontrivially palindromic in more than $3$ consecutive number bases?
Equivalently, does a $4$-palindrome exist?

There are infinitely many $2$-palindromes and $3$-palindromes. The $3$-digit case of the
$4$-palindrome problem was settled in $2019$: no $3$-digit number is a $4$-palindrome. The
general existence question remains open, and it is conjectured that no $4$-palindrome exists.

*References:*
- [mathoverflow/268590](https://mathoverflow.net/questions/268590).
- [OEIS A279093](https://oeis.org/A279093).
-/

@[expose] public section

namespace Mathoverflow268590

/--
A natural number $n$ is a nontrivial palindrome in base $b$ if $b \geq 2$, the base-$b$
expansion of $n$ has more than one digit, and that expansion is a palindrome.
-/
def IsNontrivialBasePalindrome (b n : ℕ) : Prop :=
  2 ≤ b ∧ 1 < (Nat.digits b n).length ∧ (Nat.digits b n).reverse = Nat.digits b n

/--
Can a natural number be nontrivially palindromic in four consecutive number bases?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_268590 :
    ∃ n b : ℕ, ∀ k : ℕ, k < 4 → IsNontrivialBasePalindrome (b + k) n := by
  sorry

end Mathoverflow268590
