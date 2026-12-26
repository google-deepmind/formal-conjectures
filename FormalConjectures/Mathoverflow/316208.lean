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
# Mathoverflow 316208: Permutations with vanishing reciprocal differences of adjacent squares

Zhi-Wei Sun asked whether for every $n\ge 8$ there is a permutation $\pi$ of
$\{1,\ldots,n\}$ such that
$$\sum_{0<k<n}\frac{1}{\pi(k)^2-\pi(k+1)^2}=0.$$
No such permutation exists for $1\le n\le 7$.

*References:*
- [mathoverflow/316208](https://mathoverflow.net/questions/316208).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A322099](https://oeis.org/A322099).
- Z.-W. Sun, *On permutations of {1, ..., n} and related topics*,
  [arXiv:1811.10503](https://arxiv.org/abs/1811.10503), Conjecture 4.7(ii).
-/

@[expose] public section

namespace Mathoverflow316208

/-- The value in $\{1,\ldots,n\}$ of the permutation $\pi$ at the zero-based position $k$.
The value is set to $0$ when $k\ge n$, which does not affect the sum below. -/
def entry {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : ℚ :=
  if h : k < n then ((π ⟨k, h⟩).val : ℚ) + 1 else 0

/-- For every $n\ge 8$, is there a permutation $\pi$ of $\{1,\ldots,n\}$ such that
$\sum_{0<k<n}1/(\pi(k)^2-\pi(k+1)^2)=0$? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_316208 :
    ∀ n : ℕ, 8 ≤ n → ∃ π : Equiv.Perm (Fin n),
      ∑ k ∈ Finset.range (n - 1),
        1 / (entry π k ^ 2 - entry π (k + 1) ^ 2) = 0 := by
  sorry

end Mathoverflow316208
