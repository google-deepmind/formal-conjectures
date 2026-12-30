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
# Mathoverflow 316456: Segments of the series $\sum_k 1/(p_k-1)$

Let $p_k$ be the $k$-th prime. Zhi-Wei Sun asked whether the contiguous segments
$$\sum_{k=m}^{n}\frac{1}{p_k-1}\qquad (1\le m\le n)$$
are pairwise distinct. He verified this for $1\le m\le n\le 2500$. Erdős and Niven proved
the analogous statement for the harmonic series.

*References:*
- [mathoverflow/316456](https://mathoverflow.net/questions/316456).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A261993](https://oeis.org/A261993).
-/

@[expose] public section

namespace Mathoverflow316456

/-- Are the sums $\sum_{k=m}^{n}1/(p_k-1)$ over nonempty contiguous ranges of primes
pairwise distinct? Here `Nat.nth Nat.Prime` is indexed from zero. -/
@[category research open, question, AMS 11]
theorem mathoverflow_316456 :
    ∀ m n s t : ℕ, m ≤ n → s ≤ t →
      (∑ k ∈ Finset.Icc m n, (1 : ℚ) / ((Nat.nth Nat.Prime k : ℚ) - 1)) =
        (∑ k ∈ Finset.Icc s t, (1 : ℚ) / ((Nat.nth Nat.Prime k : ℚ) - 1)) →
      m = s ∧ n = t := by
  sorry

end Mathoverflow316456
