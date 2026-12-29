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
# Powers of two with no decimal zero

The sequence lists the nonnegative exponents $k$ for which the decimal expansion of $2^k$
contains no zero. It starts with $0$ because $2^0 = 1$.

*References:*
- [A007377](https://oeis.org/A007377)
-/

@[expose] public section

namespace OeisA7377

/-- The decimal expansion of $2^k$ contains no zero. -/
def A (k : ℕ) : Prop := 0 ∉ Nat.digits 10 (2 ^ k)

@[category test, AMS 11]
theorem a_0 : A 0 := by norm_num [A]

@[category test, AMS 11]
theorem a_1 : A 1 := by norm_num [A]

@[category test, AMS 11]
theorem a_2 : A 2 := by norm_num [A]

@[category test, AMS 11]
theorem a_3 : A 3 := by norm_num [A]

@[category test, AMS 11]
theorem a_4 : A 4 := by norm_num [A]

@[category test, AMS 11]
theorem a_10 : ¬ A 10 := by norm_num [A]

@[category test, AMS 11]
theorem a_13 : A 13 := by norm_num [A]

@[category test, AMS 11]
theorem a_86 : A 86 := by norm_num [A]

@[category test, AMS 11]
theorem a_87 : ¬ A 87 := by norm_num [A]

/-- The zero in $2^{10} = 1024$ is an internal digit. -/
@[category test, AMS 11]
theorem digits_two_pow_ten : Nat.digits 10 (2 ^ 10) = [4, 2, 0, 1] := by norm_num

/--
"It is an open problem of long standing to show that 86 is the last term."
-/
@[category research open, AMS 11]
theorem greatest_exponent : IsGreatest {k : ℕ | A k} 86 := by
  sorry

end OeisA7377
