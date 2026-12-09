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
# A generalized Erdős–Sierpiński conjecture

Let `σ` be the sum-of-divisors function. The classical Erdős–Sierpiński conjecture asserts that
`σ (n + 1) = σ n` has infinitely many solutions `n`. Fatehizadeh and Luca conjecture that for all
positive integers `h` and `k` the equation `σ (n + h) = k * σ n` has infinitely many solutions.
The case `h = k = 1` is the classical conjecture.

For comparison, they show that for each fixed `h` the number of solutions up to `x` of
`σ n ∣ σ (n + h)` is `O_h (x / (log x) ^ 2)`, and that the set of solutions of
`σ (n + 1) = 2 * σ n` is infinite under Schinzel's Hypothesis H.

*Reference:* [arxiv/2609.04980](https://arxiv.org/abs/2609.04980)
**On the Divisibility Relation `σ n ∣ σ (n + h)` and a Generalized Erdős–Sierpiński Conjecture**
by *Amirali Fatehizadeh and Florian Luca*
-/

@[expose] public section

namespace Arxiv.«2609.04980»

open scoped ArithmeticFunction.sigma

/--
**Generalized Erdős–Sierpiński conjecture.** For all positive integers `h` and `k`, there are
infinitely many positive integers `n` with `σ (n + h) = k * σ n`.
-/
@[category research open, AMS 11]
theorem generalized_erdos_sierpinski (h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    {n : ℕ | 0 < n ∧ σ 1 (n + h) = k * σ 1 n}.Infinite := by
  sorry

/--
The classical **Erdős–Sierpiński conjecture**, the case `h = k = 1`: there are infinitely many
positive integers `n` with `σ (n + 1) = σ n`.
-/
@[category research open, AMS 11]
theorem erdos_sierpinski :
    {n : ℕ | 0 < n ∧ σ 1 (n + 1) = σ 1 n}.Infinite := by
  sorry

end Arxiv.«2609.04980»
