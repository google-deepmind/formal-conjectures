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
# Mathoverflow 459513

Let $k,\ell\ge 2$ be fixed positive integers. Do there exist infinitely many positive integers
$N$ such that the equation
$$\binom{m}{k}\binom{n}{\ell}=N$$
has more than four solutions $(m,n)$ in natural numbers? The case $k=\ell=2$ is of particular
interest.

Solutions are counted as ordered pairs. For positive $N$, every solution automatically satisfies
$m\ge k$ and $n\ge\ell$.

*References:*
- [mathoverflow/459513](https://mathoverflow.net/questions/459513), asked by user
  [*Stanley Yao Xiao*](https://mathoverflow.net/users/10898/stanley-yao-xiao).
- [A264961](https://oeis.org/A264961)
-/

@[expose] public section

namespace Mathoverflow459513

/-- The ordered pairs $(m,n)$ of natural numbers with $\binom{m}{k}\binom{n}{\ell}=N$. -/
def solutions (k ℓ N : ℕ) : Set (ℕ × ℕ) :=
  {p | Nat.choose p.1 k * Nat.choose p.2 ℓ = N}

/-- For all fixed $k,\ell\ge 2$, are there infinitely many positive integers $N$ with more than
four representations as $\binom{m}{k}\binom{n}{\ell}$? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_459513 :
    ∀ k ℓ : ℕ, 2 ≤ k → 2 ≤ ℓ →
      {N : ℕ | 0 < N ∧ 4 < (solutions k ℓ N).encard}.Infinite := by
  sorry

/-- Are there infinitely many positive integers that are products of two triangular numbers
$\binom{m}{2}\binom{n}{2}$ in more than four ways, counting ordered pairs $(m,n)$?

This case is solved: [Robert Israel's Pell construction](https://math.stackexchange.com/a/5156269)
gives infinitely many such products with at least six ordered representations. -/
@[category research solved, question, AMS 5 11]
theorem mathoverflow_459513.variants.two_two :
    {N : ℕ | 0 < N ∧ 4 < (solutions 2 2 N).encard}.Infinite := by
  sorry

/-- The number $36$ has the representations $(2,9)$, $(4,4)$ and $(9,2)$ for $k=\ell=2$. -/
@[category test, AMS 11]
theorem mathoverflow_459513.test_36 :
    (2, 9) ∈ solutions 2 2 36 ∧ (4, 4) ∈ solutions 2 2 36 ∧ (9, 2) ∈ solutions 2 2 36 := by
  unfold solutions; decide

end Mathoverflow459513
