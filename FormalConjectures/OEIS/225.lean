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
# Primes obtained from $2^n-1$ by deleting two binary digits

Write $N(L,j,k)=2^L-1-2^j-2^k$ for integers $1 \le j<k$ and $k+1<L$. These numbers are the
all-ones binary strings of length $L$ with the digits in positions $j$ and $k$ cleared, where
the lowest digit (position $0$) and the leading digit (position $L-1$) stay set. This is the
significant-bit condition of Wagstaff's discussion of such numbers.

For example, $N(6,1,3)=53=110101_2$ is prime.

*References:*
- [A000225](https://oeis.org/A000225) (the sequence $2^n-1$)
- [Wagstaff, *The Shortage of Primes*, §2](https://homes.cerias.purdue.edu/~ssw/shortage.pdf#page=3)
-/

@[expose] public section

namespace OeisA225

/-- The number $2^L - 1 - 2^j - 2^k$, with truncated subtraction (which does not truncate
for $j < k < L$). -/
def deletedBits (L j k : ℕ) : ℕ := 2 ^ L - 1 - 2 ^ j - 2 ^ k

/-- Are there infinitely many primes of the form $2^L-1-2^j-2^k$ with $1 \le j<k$ and $k+1<L$? -/
@[category research open, question, AMS 11]
theorem infinitely_many_primes_deletedBits :
    Set.Infinite {N : ℕ | ∃ L j k : ℕ, 1 ≤ j ∧ j < k ∧ k + 1 < L ∧
      N = deletedBits L j k ∧ N.Prime} := by
  sorry

end OeisA225
