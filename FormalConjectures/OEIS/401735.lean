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
# Greedy coloring of the square grid

Visit the points $(x,y)$ of the nonnegative integer grid in order of increasing $x+y$.
Assign each point the least nonnegative color that avoids completing an axis-parallel
square with four corners of the same color. Read each antidiagonal in increasing $x$.

*References:*
- [A401735](https://oeis.org/A401735)
-/

@[expose] public section

namespace OeisA401735

/--
The color $T(x,y)$. Each side length $i+1$ forbids at most one color. If every color
below $\min(x,y)$ is forbidden, the search returns $\min(x,y)$, which must be free.
-/
def color : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | x + 1, y + 1 =>
    let indices := List.range (min (x + 1) (y + 1))
    let forbidden := indices.filterMap fun i =>
      let c := color (x - i) (y + 1)
      if c == color (x + 1) (y - i) && c == color (x - i) (y - i) then some c else none
    indices.findIdx fun c => !(forbidden.contains c)
termination_by x y => x + y
decreasing_by all_goals omega

/-- No point on either axis can complete a square of positive side length. -/
@[category API, AMS 5]
theorem color_axes (n : ℕ) : color 0 n = 0 ∧ color n 0 = 0 := by
  cases n <;> simp [color]

/-- At index $n=s(s+1)/2+x$, with $0 \le x \le s$, the sequence gives $T(x,s-x)$. -/
def a (n : ℕ) : ℕ :=
  let s := (Nat.sqrt (8 * n + 1) - 1) / 2
  let x := n - s * (s + 1) / 2
  color x (s - x)

@[category test, AMS 5]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 5]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 5]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 5]
theorem a_3 : a 3 = 0 := by decide +kernel

@[category test, AMS 5]
theorem a_4 : a 4 = 1 := by decide +kernel

@[category test, AMS 5]
theorem a_5 : a 5 = 0 := by decide +kernel

@[category test, AMS 5]
theorem a_11 : a 11 = 1 := by decide +kernel

/-- At $(3,3)$, sides $1$ and $2$ both forbid color $1$, and side $3$ forbids color $0$. -/
@[category test, AMS 5]
theorem a_24 : a 24 = 2 := by decide +kernel

/-- The off-diagonal bound can be strict. -/
@[category test, AMS 5]
theorem color_two_one_lt : color 2 1 < color 1 1 := by decide +kernel

/--
"Conjecture: T(x,y) <= max{T(k,k): 0 <= k < x} for 0 <= y < x."
-/
@[category research open, AMS 5]
theorem color_le_diagonal_max (x y : ℕ) (h : y < x) :
    color x y ≤ (Finset.range x).sup (fun k => color k k) := by
  sorry

end OeisA401735
