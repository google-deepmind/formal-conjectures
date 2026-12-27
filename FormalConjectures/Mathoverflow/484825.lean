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
# Mathoverflow 484825

A probable prime to base $2$ is an integer $p>1$ such that
$$2^{p-1}\equiv 1\pmod p.$$
These are the odd primes together with the Fermat pseudoprimes to base $2$.
Are there infinitely many twin probable primes to base $2$, that is, infinitely many $p$ such that
both $p$ and $p+2$ are probable primes to base $2$?

The source formulates this question in terms of the zeros of
$$g(x)=f(x)^2+f(x+2)^2,\qquad
f(x)=\sin(\pi x)^2+\sin\left(\pi\frac{2^{x-1}-1}{x}\right)^2.$$

*References:*
- [mathoverflow/484825](https://mathoverflow.net/questions/484825), asked by user
  [*joro*](https://mathoverflow.net/users/12481/joro).
- [mathoverflow/216115](https://mathoverflow.net/questions/216115)
-/

@[expose] public section

namespace Mathoverflow484825

/-- Are there infinitely many $p>1$ such that both $p$ and $p+2$ are probable primes to
base $2$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_484825 :
    {p : ℕ | 1 < p ∧ p.ProbablePrime 2 ∧ (p + 2).ProbablePrime 2}.Infinite := by
  sorry

/-- The pair $(3,5)$ consists of twin primes, and $(561,563)$ is a pair of probable primes to
base $2$ in which $561$ is composite. -/
@[category test, AMS 11]
theorem mathoverflow_484825.test_small :
    (Nat.ProbablePrime 3 2 ∧ Nat.ProbablePrime 5 2) ∧
      (Nat.FermatPsp 561 2 ∧ Nat.ProbablePrime 563 2) := by
  unfold Nat.FermatPsp Nat.ProbablePrime
  decide +kernel

end Mathoverflow484825
