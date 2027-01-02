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
# OEIS A066109

Numbers $k$ such that $\sigma_4(k)/\sigma_2(k)$ is a prime number.
It is not known whether every positive $k$ for which $\sigma_4(k)/\sigma_2(k)$ is a prime is either
$20$ or an even power of a prime ($k = p^{2e}$ for some prime $p$ and $e > 0$).

*References:*
- [OEIS A066109](https://oeis.org/A066109)
-/

@[expose] public section

namespace OeisA066109

/-- The sum of the $r$-th powers of the divisors of $k$. -/
def sigmaPow (r k : Nat) : Nat :=
  (Nat.divisors k).sum (fun d => d ^ r)

/--
Is every positive $k$ for which $\sigma_4(k)/\sigma_2(k)$ is prime either $20$
or an even power of a prime?
-/
@[category research open, question, AMS 11]
theorem oeis_a066109_conjecture :
    ∀ k : ℕ, 0 < k → (∃ q : ℕ, q.Prime ∧ sigmaPow 4 k = q * sigmaPow 2 k) →
      k = 20 ∨ (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ k = p ^ (2 * e)) := by
  sorry

/-- The ratio $\sigma_4(20)/\sigma_2(20)$ is $313$. -/
@[category test, AMS 11]
theorem sigmaPow_20_test : sigmaPow 4 20 = 313 * sigmaPow 2 20 := by
  decide

end OeisA066109
