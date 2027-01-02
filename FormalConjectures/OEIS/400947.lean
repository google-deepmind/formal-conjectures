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
# OEIS A400947

Numbers $w$ such that the Diophantine equation $x^2 + y^3 + z^4 = w^5$, with pairwise distinct
positive integers $x, y, z, w$, has a unique positive integer solution.

*References:*
- [OEIS A400947](https://oeis.org/A400947)
-/

@[expose] public section

namespace OeisA400947

/--
The positive integer solutions $(x, y, z)$ of $x^2 + y^3 + z^4 = w^5$ in which $x, y, z, w$ are
pairwise distinct.
-/
def solutions (w : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {s | 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 ∧ s.1 ^ 2 + s.2.1 ^ 3 + s.2.2 ^ 4 = w ^ 5 ∧
    s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.1 ≠ w ∧ s.2.1 ≠ s.2.2 ∧ s.2.1 ≠ w ∧ s.2.2 ≠ w}

/--
Conjecture: $2099$ is the largest integer $d$ such that $a^2 + b^3 + c^4 = d^5$, with
$a, b, c, d$ pairwise distinct, has exactly one positive integer solution.
-/
@[category research open, AMS 11]
theorem largest_unique_solution (d : ℕ) (hd : 0 < d) (h : ∃! s, s ∈ solutions d) :
    d ≤ 2099 := by
  sorry

end OeisA400947
