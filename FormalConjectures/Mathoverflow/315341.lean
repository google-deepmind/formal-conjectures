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
# Mathoverflow 315341: Permutations producing primes from quadratic expressions

Zhi-Wei Sun conjectured that for every positive integer $n$ there is a permutation $\pi$ of
$\{1,\ldots,n\}$ such that $k^2+k\pi(k)+\pi(k)^2$ is prime for all $k$, and that for every
positive integer $n\ne 7$ there is a permutation such that $k^2+\pi(k)^2$ is prime for all $k$.
The third part of the source, on the number of such permutations being a square, was explained
in the comments and is not included.

*References:*
- [mathoverflow/315341](https://mathoverflow.net/questions/315341).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [Z.-W. Sun, On permutations and related topics](https://arxiv.org/abs/1811.10503).
- [OEIS A321610](https://oeis.org/A321610).
-/

@[expose] public section

namespace Mathoverflow315341

/-- For every positive integer $n$, there is a permutation $\pi$ of $\{1,\ldots,n\}$ such that
$k^2+k\pi(k)+\pi(k)^2$ is prime for every $k\in\{1,\ldots,n\}$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_315341 :
    ∀ n : ℕ, 0 < n → ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n,
      Nat.Prime (((k : ℕ) + 1) ^ 2 + ((k : ℕ) + 1) * ((π k : ℕ) + 1) +
        ((π k : ℕ) + 1) ^ 2) := by
  sorry

/-- For every positive integer $n\ne 7$, there is a permutation $\pi$ of $\{1,\ldots,n\}$ such
that $k^2+\pi(k)^2$ is prime for every $k\in\{1,\ldots,n\}$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_315341.variants.sum_of_squares :
    ∀ n : ℕ, 0 < n → n ≠ 7 → ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n,
      (((k : ℕ) + 1) ^ 2 + ((π k : ℕ) + 1) ^ 2).Prime := by
  sorry

end Mathoverflow315341
