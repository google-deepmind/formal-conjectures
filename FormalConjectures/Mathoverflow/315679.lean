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
# Mathoverflow 315679: Chen primes and permutations

Let $p_k$ be the $k$-th prime. Zhi-Wei Sun asked whether, for every positive integer $n$, there
are even and odd permutations $\sigma$ of $\{1,\ldots,n\}$ such that $p_kp_{\sigma(k)}-2$ is
prime for every $k$, with the odd case restricted to $n>2$.

*References:*
- [mathoverflow/315679](https://mathoverflow.net/questions/315679).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A321855](https://oeis.org/A321855).
- Zhi-Wei Sun, *On permutations of $\{1,\ldots,n\}$ and related topics*,
  [arXiv:1811.10503](https://arxiv.org/abs/1811.10503).
-/

@[expose] public section

namespace Mathoverflow315679

/-- The permutation $\sigma$ of $\{0,\ldots,n-1\}$, corresponding to a permutation of
$\{1,\ldots,n\}$ by shifting indices, satisfies that $p_kp_{\sigma(k)}-2$ is prime for every
$k$. Here `Nat.nth Nat.Prime k` is the $(k+1)$-st prime. -/
def IsPrimeProductPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, Nat.Prime (Nat.nth Nat.Prime k.val * Nat.nth Nat.Prime (σ k).val - 2)

/-- Is it true that for every positive integer $n$ there is an even permutation $\sigma$ of
$\{1,\ldots,n\}$ such that $p_kp_{\sigma(k)}-2$ is prime for all $k$, and that for every
$n>2$ there is an odd permutation with the same property? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_315679 :
    (∀ n : ℕ, 0 < n → ∃ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ = 1 ∧ IsPrimeProductPermutation σ) ∧
    (∀ n : ℕ, 2 < n → ∃ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ = -1 ∧ IsPrimeProductPermutation σ) := by
  sorry

end Mathoverflow315679
