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
# Mathoverflow 514243: Splitting the interior of Pascal's triangle by a straight line

Consider the first $n$ rows of Pascal's triangle, with the boundary entries equal to $1$
removed. The remaining entries are $\binom{r}{k}$ for $0<k<r<n$. The source asks whether
there exists $n$ such that a straight line passing through none of these entries divides them
into two regions with equal sums.

*References:*
- [mathoverflow/514243](https://mathoverflow.net/questions/514243).
- [Mathematics Stack Exchange 4815847](https://math.stackexchange.com/questions/4815847).
- Asked by [*Dan*](https://mathoverflow.net/users/494920/dan).
-/

@[expose] public section

namespace Mathoverflow514243

/-- The positions $(r,k)$ of the interior entries of the first $n$ rows of Pascal's triangle. -/
def interior (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun x => 0 < x.2 ∧ x.2 < x.1

/-- The value at $(r,k)$ of the affine function defining the line $ar+bk+c=0$. -/
def lineValue (a b c : ℝ) (x : ℕ × ℕ) : ℝ :=
  a * (x.1 : ℝ) + b * (x.2 : ℝ) + c

/-- Does there exist $n \ge 3$ such that a straight line avoiding all interior entries of the
first $n$ rows of Pascal's triangle splits those entries into two sets with equal sums?

The bound $3 \le n$ is needed: for $n \le 2$ the interior is empty, so every line avoids it
and both sums are zero. For $n \ge 3$ the interior is nonempty and every interior entry is
positive, so equal sums force both sides of the line to contain entries. -/
@[category research open, question, AMS 5 11 52]
theorem mathoverflow_514243 :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ x ∈ interior n, lineValue a b c x ≠ 0) ∧
      (∑ x ∈ (interior n).filter (fun x => 0 < lineValue a b c x), Nat.choose x.1 x.2) =
      (∑ x ∈ (interior n).filter (fun x => lineValue a b c x < 0), Nat.choose x.1 x.2) := by
  sorry

end Mathoverflow514243
