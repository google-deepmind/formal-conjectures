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
# Mathoverflow 518465

Consider the equation
$$n^{n+1}+(n+1)^{n+2}=y^k$$
in positive integers $n,y$ and integers $k\ge 2$.
It is conjectured that $(n,y,k)=(1,3,2)$ is the only solution.

*References:*
- [mathoverflow/518465](https://mathoverflow.net/questions/518465), asked by user
  [*John1113312*](https://mathoverflow.net/users/602121/john1113312).
-/

@[expose] public section

namespace Mathoverflow518465

/-- The only solution of $n^{n+1}+(n+1)^{n+2}=y^k$ in positive integers $n,y$ and integers
$k\ge 2$ is $(n,y,k)=(1,3,2)$. -/
@[category research open, AMS 11]
theorem mathoverflow_518465 (n y k : ℕ) (hn : 0 < n) (hy : 0 < y) (hk : 2 ≤ k)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) :
    n = 1 ∧ y = 3 ∧ k = 2 := by
  sorry

/-- The triple $(1,3,2)$ is a solution. -/
@[category test, AMS 11]
theorem mathoverflow_518465.test_one : 1 ^ (1 + 1) + (1 + 1) ^ (1 + 2) = 3 ^ 2 := by
  norm_num

end Mathoverflow518465
