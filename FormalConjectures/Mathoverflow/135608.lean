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
# Mathoverflow 135608

Euler's conjecture: for every positive integer $n$, the number $8n + 3$ can be written as
$(2k - 1)^2 + 2p$, where $k$ is a positive integer and $p$ is a prime.

*References:*
- [mathoverflow/135608](https://mathoverflow.net/questions/135608), asked by user
  [*Ziang Chen*](https://mathoverflow.net/users/36421/ziang-chen).
- L. Euler, *De inductione ad plenam certitudinem evehenda* (E566), Acta Academiae Scientiarum
  Imperialis Petropolitanae 1780: II (1784), 38–48, §§6–8,
  [Euler Archive](https://scholarlycommons.pacific.edu/euler-works/566/). Euler asks for a prime
  $p \equiv 1 \pmod 4$, counting $1$ among them; the congruence holds automatically, since an odd
  square is $1$ modulo $8$.
-/

@[expose] public section

namespace Mathoverflow135608

/-- Euler's conjecture: every number $8n + 3$ with $n \ge 1$ is the sum of the square of a
positive odd integer and twice a prime. -/
@[category research open, AMS 11]
theorem mathoverflow_135608 (n : ℕ) (hn : 0 < n) :
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p := by
  sorry

end Mathoverflow135608
