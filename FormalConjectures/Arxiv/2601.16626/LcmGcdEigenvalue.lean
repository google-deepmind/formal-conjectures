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
# A generalized eigenvalue of the LCM and GCD matrices

Jorma K. Merikoski, Pentti Haukkanen, Antonio Sasaki and Timo Tossavainen,
*On Generalized Eigenvalues of MAX Matrices to MIN Matrices and of LCM Matrices to GCD Matrices*.

*References:*
- [arXiv:2601.16626v1, Conjecture 5](https://arxiv.org/pdf/2601.16626v1#page=5)
-/

@[expose] public section

namespace Arxiv.«2601.16626»

/--
Conjecture 5: for $n>3$, the LCM matrix on $1,\ldots,n$ has generalized eigenvalue
$-1$ relative to the GCD matrix on the same indices exactly when the binary expansion
of $n$ starts with $10$, i.e. $2\cdot 2^k\le n<3\cdot 2^k$ for some $k\ge 0$.
The vector witnessing the generalized eigenvalue must be nonzero.
-/
@[category research open, AMS 11 15]
theorem lcm_gcd_eigenvalue (n : ℕ) (hn : 3 < n) :
    (∃ x : Fin n → ℂ, x ≠ 0 ∧ ∀ i : Fin n,
      (∑ j : Fin n, (Nat.lcm (i.val + 1) (j.val + 1) : ℂ) * x j) =
        -(∑ j : Fin n, (Nat.gcd (i.val + 1) (j.val + 1) : ℂ) * x j)) ↔
    ∃ k : ℕ, 2 * 2 ^ k ≤ n ∧ n < 3 * 2 ^ k := by
  sorry

end Arxiv.«2601.16626»
