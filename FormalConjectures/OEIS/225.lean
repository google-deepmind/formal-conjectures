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

Write $N(L,j,k)=2^L-1-2^j-2^k$ for integers $0 \le j<k<L$. These numbers are the all-ones
binary strings of length $L$ with the digits in positions $j$ and $k$ cleared.

If $k<L-1$, then $N$ has exactly two zero digits among its $L$ binary digits. Wagstaff's
paper (Experimental Mathematics 10(2), 2001) states in its abstract that for $m\ge3$ there is
no prime with $2m$ binary digits, exactly two of them zero. So for even $L\ge6$ and $k<L-1$ no such
prime exists, and only odd $L$ can give primes. A later version of the paper states the
result for $m\ge1$; the range is checked against the published version.

*References:*
- [A000225](https://oeis.org/A000225) (the sequence $2^n-1$)
- S. S. Wagstaff Jr., Prime numbers with a fixed number of one bits or zero bits in their binary representation, Experimental Mathematics 10(2) (2001).
-/

@[expose] public section

namespace OeisA225

/-- The number $2^L - 1 - 2^j - 2^k$, with truncated subtraction (which does not truncate
for $j < k < L$). -/
def deletedBits (L j k : ℕ) : ℕ := 2 ^ L - 1 - 2 ^ j - 2 ^ k

/-- Are there infinitely many primes of the form $2^L-1-2^j-2^k$ with $0 \le j<k<L$? -/
@[category research open, question, AMS 11]
theorem infinitely_many_primes_deletedBits :
    Set.Infinite {N : ℕ | ∃ L j k : ℕ, j < k ∧ k < L ∧ N = deletedBits L j k ∧ N.Prime} := by
  sorry

end OeisA225
