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
# Central trinomial coefficients

Central trinomial coefficients: largest coefficient of $(1 + x + x^2)^n$, which is the coefficient
of $x^n$ in the expansion of $(1 + x + x^2)^n$.

*References:*
- [A002426](https://oeis.org/A002426)-/

@[expose] public section

namespace OeisA2426

/-- Value of the sequence `Nat.centralTrinomial` at 0. -/
@[category test, AMS 11]
theorem a_0 : Nat.centralTrinomial 0 = 1 := by rfl

/-- Value of the sequence `Nat.centralTrinomial` at 1. -/
@[category test, AMS 11]
theorem a_1 : Nat.centralTrinomial 1 = 1 := by rfl

/-- Value of the sequence `Nat.centralTrinomial` at 2. -/
@[category test, AMS 11]
theorem a_2 : Nat.centralTrinomial 2 = 3 := by rfl

/-- Value of the sequence `Nat.centralTrinomial` at 3. -/
@[category test, AMS 11]
theorem a_3 : Nat.centralTrinomial 3 = 7 := by rfl

/-- Value of the sequence `Nat.centralTrinomial` at 4. -/
@[category test, AMS 11]
theorem a_4 : Nat.centralTrinomial 4 = 19 := by rfl

/--
An integer $n > 3$ is prime if and only if $a(n) \equiv 1 \pmod{n^2}$.
We have verified this for $n$ up to $8 \cdot 10^5$, and proved that $a(p) \equiv 1 \pmod{p^2}$
for any prime $p > 3$ (cf. A277640).
- Zhi-Wei Sun, Nov 30 2016-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 3 < n) :
    n.Prime ↔ Nat.centralTrinomial n ≡ 1 [MOD n ^ 2] := by
  sorry

end OeisA2426
