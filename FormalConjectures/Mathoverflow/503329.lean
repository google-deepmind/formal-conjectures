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
# Mathoverflow 503329: Connected components of the prime graph with power-of-two differences

Let $\Gamma$ be the graph whose vertices are the prime numbers, with an edge between two vertices
when they differ by a power of $2$. The question asks whether $\Gamma$ has exactly one infinite
connected component, infinitely many isolated vertices, and no other connected components.
It also asks whether $52504261$ is the smallest isolated vertex.

Here the powers of $2$ are $2^k$ for $k \ge 0$. Including $2^0 = 1$ connects $2$ and $3$.
If only $k \ge 1$ is allowed, then $2$ itself is isolated; this convention is recorded as a
variant. The choice affects only the edge between $2$ and $3$, and $3$ is also connected to $5$,
so it does not affect the first question.

The first question has a negative answer: there are two distinct connected components that each
contain an edge, separated by a congruence obstruction. The minimality questions remain open.

*References:*
- [mathoverflow/503329](https://mathoverflow.net/questions/503329).
- Asked by [*Stefan Kohl*](https://mathoverflow.net/users/28104/stefan-kohl).
- [OEIS A263645](https://oeis.org/A263645).
-/

@[expose] public section

namespace Mathoverflow503329

/-- The graph on the prime numbers in which distinct primes are adjacent when their difference
is $2^k$ for some $k \ge m$. -/
def primeGraph (m : ℕ) : SimpleGraph {p : ℕ // p.Prime} :=
  SimpleGraph.fromRel fun p q => ∃ k : ℕ, m ≤ k ∧ q.1 = p.1 + 2 ^ k

/-- Does the graph of primes differing by a power of $2$ have exactly one infinite connected
component, infinitely many isolated vertices, and no other connected components?

The answer is no. A Lean 4 refutation exhibits two distinct connected components that each
contain an edge, so either some finite component is not a singleton or there is more than one
infinite component; see the
[pinned refutation](https://github.com/lefttosolve2/open-math-agents/blob/6686fb14df7756d31af075441d5aa1f9525e8015/proofs/mo-503329.lean#L351-L364).
-/
@[category research solved, question, AMS 5 11]
theorem mathoverflow_503329 :
    ¬ ((∃! C : (primeGraph 0).ConnectedComponent, C.supp.Infinite) ∧
    {p : {p : ℕ // p.Prime} | ∀ q, ¬ (primeGraph 0).Adj p q}.Infinite ∧
    ∀ C : (primeGraph 0).ConnectedComponent, C.supp.Finite → C.supp.Subsingleton) := by
  sorry

/-- Is $52504261$ the smallest isolated vertex of the graph of primes differing by a power
of $2$, where $2^0 = 1$ is allowed? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_503329.variants.smallest_isolated :
    IsLeast {n : ℕ | ∃ hp : n.Prime, ∀ q, ¬ (primeGraph 0).Adj ⟨n, hp⟩ q} 52504261 := by
  sorry

/-- If only differences $2^k$ with $k \ge 1$ are allowed, is $52504261$ the smallest odd
isolated prime? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_503329.variants.smallest_odd_isolated :
    IsLeast {n : ℕ | ∃ hp : n.Prime, Odd n ∧ ∀ q, ¬ (primeGraph 1).Adj ⟨n, hp⟩ q} 52504261 := by
  sorry

end Mathoverflow503329
