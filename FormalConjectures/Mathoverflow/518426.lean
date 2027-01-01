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
# Mathoverflow 518426

For an integer $t \geq 1$, consider the equation $\binom{n}{k} = \binom{n-t}{k+t}$ with $1 \leq k$ and $k+2t \leq n$. 
For $t=1$, this is a variant of Singmaster's equation which has infinitely many solutions.
It is conjectured that for any $t \geq 2$, the number of such pairs $(n, k)$ is finite.

*References:*
- [mathoverflow/518426](https://mathoverflow.net/questions/518426)
- [arXiv:1411.4111](https://arxiv.org/abs/1411.4111)
-/

@[expose] public section

namespace Mathoverflow518426

/-- For every integer $t \geq 2$, the set of pairs $(n, k)$ such that $1 \leq k$, $k + 2t \leq n$, 
and $\binom{n}{k} = \binom{n-t}{k+t}$ is finite. -/
@[category research open, AMS 5 11]
theorem mathoverflow_518426 (t : ℕ) (ht : t ≥ 2) :
    Set.Finite {p : ℕ × ℕ | 
      1 ≤ p.2 ∧ 
      p.2 + 2 * t ≤ p.1 ∧ 
      Nat.choose p.1 p.2 = Nat.choose (p.1 - t) (p.2 + t)} := by
  sorry

/-- Test case for $t = 1$: show that $(15, 5)$ is a solution to $\binom{n}{k} = \binom{n-t}{k+t}$. -/
@[category test, AMS 5 11]
theorem test_t_one_solution :
    Nat.choose 15 5 = Nat.choose (15 - 1) (5 + 1) := by
  -- 15 choose 5 = 3003
  -- 14 choose 6 = 3003
  rfl

end Mathoverflow518426
