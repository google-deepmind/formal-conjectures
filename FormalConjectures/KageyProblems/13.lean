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
# Kagey Problem 13

For a positive integer $n$, OEIS A261865 is the least positive integer $k$ for
which a positive integer multiple of $\sqrt{k}$ lies strictly between $n$ and
$n + 1$.

For every squarefree $j \geq 2$, the set of positive indices where the sequence
has value $j$ has natural density

$$
\frac{1}{\sqrt{j}}
\prod_{\substack{2 \leq s < j \\ s\text{ squarefree}}}
\left(1 - \frac{1}{\sqrt{s}}\right).
$$

*References:*
- [Peter Kagey, Problem 13](https://peterkagey.com/problems/013/)
- [Peter Kagey, My favorite sequences: A261865](https://peterkagey.com/blog/2021/05/my-favorite-sequences-a261865/)
- [OEIS A261865](https://oeis.org/A261865)
-/

@[expose] public section

namespace KageyProblems13

/-- A positive integer multiple of $\sqrt{k}$ lies strictly in $(n, n + 1)$. -/
def Hits (k n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    (n : ℝ) < (m : ℝ) * Real.sqrt (k : ℝ) ∧
      (m : ℝ) * Real.sqrt (k : ℝ) < (n : ℝ) + 1

/-- $k$ is the least positive radicand that hits $(n, n + 1)$. -/
def IsValue (n k : ℕ) : Prop :=
  0 < k ∧ Hits k n ∧ ∀ r : ℕ, 0 < r → r < k → ¬ Hits r n

/-- The predicted density for the value $j$ in OEIS A261865. -/
noncomputable def predictedDensity (j : ℕ) : ℝ :=
  (1 / Real.sqrt (j : ℝ)) *
    ∏ s ∈ (Finset.Ico 2 j).filter Squarefree,
      (1 - 1 / Real.sqrt (s : ℝ))

/--
For every squarefree $j \geq 2$, the positive indices where $j$ is the least
successful radicand have the predicted natural density. The bound $j \geq 2$ is necessary: the
value $1$ never occurs, but the formula gives $1$ for $j = 1$.

*Proof sketch.*
1. For $s \geq 2$, a multiple of $\sqrt{s}$ lies in $(n, n + 1)$ if and only if the
   fractional part of $n / \sqrt{s}$ exceeds $1 - 1 / \sqrt{s}$.
2. The radicand $1$ never succeeds. If $c^2 s$ succeeds at $n$, then so does $s$. So $j$ is the
   least successful radicand if and only if $j$ succeeds and every squarefree $s$ with
   $2 \leq s < j$ fails.
3. The numbers $1$ and $1 / \sqrt{s}$, for squarefree $s$ with $2 \leq s \leq j$, are linearly
   independent over $\mathbb{Q}$. By Weyl's criterion, the vectors $(n / \sqrt{s})_s$ are
   equidistributed modulo $1$.
4. The conditions in step 2 define a box with boundary of measure zero. Its side length is
   $1 / \sqrt{j}$ in coordinate $j$ and $1 - 1 / \sqrt{s}$ in each coordinate $s < j$. The
   density is the volume of the box, which is the product of these lengths.

Solved by Dominic Dabish, with a
[Lean proof](https://github.com/DomTheDeveloper/formal-conjectures/blob/796f5e8919a844d78e8bb683d1974e118aa263ee/FormalConjectures/OEIS/261865FinalAudit.lean).
-/
@[category research solved, AMS 11]
theorem density_formula (j : ℕ) (hj : 2 ≤ j) (hsq : Squarefree j) :
    {n : ℕ | 0 < n ∧ IsValue n j}.HasDensity (predictedDensity j) := by
  sorry

end KageyProblems13
