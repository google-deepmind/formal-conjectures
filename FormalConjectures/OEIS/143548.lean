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
# OEIS A143548

Irregular triangle of numbers $k < p^2$ such that $p^2$ divides $k^{p-1}-1$, where $p$ is the $n$-th
prime. An open question is whether every positive integer $m$ appears in this sequence, i.e., whether
for every $m \geq 1$, there exists a prime $p$ such that $m < p^2$ and $m^{p-1} \equiv 1 \pmod{p^2}$.

*References:*
- [OEIS A143548](https://oeis.org/A143548)
-/

@[expose] public section

namespace OeisA143548

/--
Conjecture that every positive integer $m$ appears in the sequence A143548.
Specifically, for every $m \geq 1$, there exists a prime $p$ such that $m < p^2$ and
$m^{p-1} \equiv 1 \pmod{p^2}$.
-/
@[category research open, AMS 11]
theorem every_m_in_sequence :
    ∀ m : ℕ, 1 ≤ m → ∃ p : ℕ, p.Prime ∧ m < p ^ 2 ∧ m ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  sorry

/--
Verification for $m=1$: $1 < 2^2$ and $1^{2-1} = 1 \equiv 1 \pmod{4}$.
-/
@[category test, AMS 11]
theorem example_m_one : ∃ p : ℕ, p.Prime ∧ 1 < p ^ 2 ∧ 1 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  exact ⟨2, Nat.prime_two, by decide, by decide⟩

/--
Verification for $m=3$: $3 < 11^2 = 121$ and $3^{11-1} = 3^{10} = 59049$.
$59049 - 1 = 59048 = 121 \times 488$.
-/
@[category test, AMS 11]
theorem example_m_three : ∃ p : ℕ, p.Prime ∧ 3 < p ^ 2 ∧ 3 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  exact ⟨11, by norm_num, by decide, by decide⟩

end OeisA143548
