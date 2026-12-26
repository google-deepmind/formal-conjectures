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
# Mathoverflow 393993

Is $40$ the largest natural number $n$ such that all zero digits in the decimal representation of
$n!$ occur at the end?

For example, $40! = 815915283247897734345611269596115894272000000000$ has no internal zero digit.

*References:*
- [mathoverflow/393993](https://mathoverflow.net/questions/393993), asked by user
  [*domotorp*](https://mathoverflow.net/users/955/domotorp).
- [OEIS A182049](https://oeis.org/A182049)
-/

@[expose] public section

namespace Mathoverflow393993

/-- All zero digits of the decimal representation of $n!$ are trailing zeroes.
The function `Nat.digits` lists digits starting with the least significant one. -/
def OnlyTrailingZeros (n : ℕ) : Prop :=
  0 ∉ (Nat.digits 10 n.factorial).dropWhile (· == 0)

instance (n : ℕ) : Decidable (OnlyTrailingZeros n) :=
  inferInstanceAs (Decidable (0 ∉ (Nat.digits 10 n.factorial).dropWhile (· == 0)))

/-- $40!$ has no internal zero digits. -/
@[category test, AMS 11]
theorem onlyTrailingZeros_40 : OnlyTrailingZeros 40 := by
  decide +kernel

/-- $41!$ has an internal zero digit. -/
@[category test, AMS 11]
theorem not_onlyTrailingZeros_41 : ¬ OnlyTrailingZeros 41 := by
  decide +kernel

/-- Is $40$ the largest $n$ such that all zero digits of $n!$ are trailing zeroes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_393993 :
    ∀ n : ℕ, 40 < n → ¬ OnlyTrailingZeros n := by
  sorry

end Mathoverflow393993
