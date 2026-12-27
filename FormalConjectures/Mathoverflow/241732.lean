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
# Mathoverflow 241732: Infinitely many complete prefixes of the greedy prime-sum sequence

Let $x_1=1$, and let $x_n$ be the smallest positive integer not among $x_1,\ldots,x_{n-1}$
such that $x_n+x_{n-1}$ is prime. This is OEIS A055265. Call $n$ a wabbity number if
$\{x_1,\ldots,x_n\}=\{1,\ldots,n\}$ (OEIS A070942).

B. L. Koch proved that every positive integer occurs in this sequence. Whether there are
infinitely many complete prefixes remains a separate question; see Question 3 of Strach.

*References:*
- [mathoverflow/241732](https://mathoverflow.net/questions/241732).
- [OEIS A055265](https://oeis.org/A055265).
- [OEIS A070942](https://oeis.org/A070942).
- B. L. Koch, *Watts's greedy prime-sum sequence is a permutation*, Zenodo (2026),
  [doi:10.5281/zenodo.25009749](https://doi.org/10.5281/zenodo.25009749).
- V. Strach, *Greedy prime-sum sequences: the deviation from the index is unbounded* (2026),
  [alphaXiv](https://www.alphaxiv.org/abs/2612.prime-sum-sequences).
- Asked by [*Bugs Bunny*](https://mathoverflow.net/users/5301/bugs-bunny).
-/

@[expose] public section

namespace Mathoverflow241732

/-- The list of the first $n+1$ terms of the greedy prime-sum sequence. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := terms n
    l ++ [sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (m + l.getLastD 1).Prime}]

/-- The greedy prime-sum sequence, indexed from $1$. The value at $0$ is unused. -/
noncomputable def x (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).getLastD 0

/-- Are there infinitely many positive integers $n$ such that the first $n$ terms of the greedy
prime-sum sequence form a permutation of $\{1,\ldots,n\}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_241732 :
    {n : ℕ | 0 < n ∧ x '' Set.Icc 1 n = Set.Icc 1 n}.Infinite := by
  sorry

end Mathoverflow241732
