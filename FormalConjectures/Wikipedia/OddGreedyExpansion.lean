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
# The Odd Greedy Expansion Conjecture

For a rational number $q \in (0, 1)$ with odd denominator, the *odd greedy algorithm*
constructs a representation of $q$ as a sum of distinct unit fractions with odd denominators:
starting from $(q_0, m_0) = (q, 1)$, as long as $q_k > 0$, choose the smallest odd integer
$m_{k+1} > m_k$ such that $1 / m_{k+1} \le q_k$, and set $q_{k+1} = q_k - 1 / m_{k+1}$.

Unlike the ordinary Sylvester–Fibonacci greedy algorithm (which always terminates because the
numerator strictly decreases), the odd greedy algorithm can increase the numerator, and it is an
open problem—posed by Sherman Stein and popularized by Erdős, Graham, and Wagon—whether the odd
greedy expansion terminates in finitely many steps for every rational $q \in (0, 1)$ with odd
denominator.

*References:*
- [Wikipedia: Greedy algorithm for Egyptian fractions](https://en.wikipedia.org/wiki/Greedy_algorithm_for_Egyptian_fractions)
-/

@[expose] public section

namespace OddGreedyExpansion

/-- The smallest odd natural number greater than or equal to `c`. -/
def nextOddGe (c : ℕ) : ℕ :=
  if c % 2 = 1 then c else c + 1

/-- One step of the odd greedy algorithm on state `(q, prev)`, where `q` is the remaining
rational value and `prev` is the previous odd denominator (initialized to `1`). When `q ≤ 0`,
the state stays fixed at `(0, prev)`. -/
def oddGreedyStep (state : ℚ × ℕ) : ℚ × ℕ :=
  if state.1 ≤ 0 then
    (0, state.2)
  else
    let m := max (state.2 + 2) (nextOddGe ⌈state.1⁻¹⌉₊)
    (state.1 - (1 : ℚ) / (m : ℚ), m)

/-- The `k`-th state of the odd greedy algorithm starting from `(q, 1)`. -/
def oddGreedyIter (q : ℚ) (k : ℕ) : ℚ × ℕ :=
  oddGreedyStep^[k] (q, 1)

/--
**The Odd Greedy Expansion Conjecture** (Stein; Erdős–Graham; Wagon).

For every rational number $q \in (0, 1)$ with odd denominator `q.den`, the odd greedy algorithm
terminates in finitely many steps (reaches remainder $0$).
-/
@[category research open, AMS 11]
theorem odd_greedy_expansion_conjecture (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1)
    (hodd : Odd q.den) :
    ∃ k : ℕ, (oddGreedyIter q k).1 = 0 := by
  sorry

/-- For $q = 1 / 3$, the odd greedy algorithm terminates in $1$ step. -/
@[category test, AMS 11]
theorem oddGreedy_one_third : (oddGreedyIter (1 / 3) 1).1 = 0 := by
  norm_num [oddGreedyIter, oddGreedyStep, nextOddGe]

/-- For $q = 3 / 5 = 1 / 3 + 1 / 5 + 1 / 15$, the odd greedy algorithm terminates in $3$ steps. -/
@[category test, AMS 11]
theorem oddGreedy_three_fifths : (oddGreedyIter (3 / 5) 3).1 = 0 := by
  norm_num [oddGreedyIter, oddGreedyStep, nextOddGe]

/-- For $q = 2 / 3 = 1 / 3 + 1 / 5 + 1 / 9 + 1 / 45$, the odd greedy algorithm terminates in
$4$ steps. -/
@[category test, AMS 11]
theorem oddGreedy_two_thirds : (oddGreedyIter (2 / 3) 4).1 = 0 := by
  norm_num [oddGreedyIter, oddGreedyStep, nextOddGe]

end OddGreedyExpansion
