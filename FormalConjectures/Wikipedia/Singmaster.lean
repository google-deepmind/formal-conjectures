/-
Copyright 2025 The Formal Conjectures Authors.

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
# Singmaster's conjecture

Singmaster's conjecture says that for any integer $t>1$, the number of solutions to the equation:

$\binom{n}{k} = t,\quad 1 \le k < n,$

with $\binom{n}{k}$ being the numbers that appear in Pascal's triangle, is bounded by a global
constant $O(1)$.

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Singmaster%27s_conjecture)
-/

@[expose] public section

namespace Singmaster

/--
The set of pairs (n, k) representing the solutions to the equation
`Nat.choose n k = t` for a given `t`, under the constraint `1 ≤ k < n`.
-/
def solutions (t : ℕ) : Set (ℕ × ℕ) :=
  {(n, k) | 1 ≤ k ∧ k < n ∧ Nat.choose n k = t}

/--
Singmaster's conjecture: the number of times any number $t > 1$ appears in
Pascal's triangle is bounded.

Sebastien Kawada proved the uniform bound $2^{10^{98}}$.
See the [Lean proof](https://github.com/chreia/singmaster/blob/686b0d7e4a35041432e4e968a154fea43b363cf8f122db70f324fca8b3fff495/Singmaster.lean#L42-L52)
and the [archived source and proof outline](https://doi.org/10.5281/zenodo.25804372).
-/
@[category research solved, AMS 11]
theorem singmaster: ∃ (C : ℕ), ∀ (t : ℕ), t > 1 →
    (Singmaster.solutions t).Finite ∧ (Singmaster.solutions t).ncard ≤ C := by
  sorry

end Singmaster
