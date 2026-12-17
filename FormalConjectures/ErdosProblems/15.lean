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
# Erdős Problem 15: Convergence of Series with Primes

*References:*
- [erdosproblems.com/15](https://www.erdosproblems.com/15)
- [Er98] Erdős, Paul, *Some of my new and almost new problems and results in combinatorial
  number theory*. Number theory (Eger, 1996) (1998), 169–180.
-/

@[expose] public section

namespace Erdos15

open Filter Topology

/--
Is it true that $\sum_{n=1}^\infty(-1)^n\frac{n}{p_n}$ converges,
where $p_n$ is the sequence of primes?

Note: In the problem statement, $p_n$ is the $n$-th prime, indexed such that $p_1=2, p_2=3, \ldots$.
We 0-index here to reflect how Nat.nth works.

Note: convergence here is convergence of the sequence of partial sums, which is what the
problem asks about. `Summable` would be the wrong notion: it is unconditional summability,
equivalent over $\mathbb{R}$ to absolute convergence, and $\sum_n n/p_n$ diverges.
-/
@[category research open, question, AMS 11]
theorem erdos_15 :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l) := by
  sorry

/--
Erdős [Er98] conjectured that
$$\sum_{n=1}^\infty \frac{(-1)^n}{n(p_{n+1}-p_n)}$$
converges. With $n=k+1$, the gap $p_{n+1}-p_n$ is given by `primeGap k`.
-/
@[category research open, AMS 11]
theorem erdos_15.variants.prime_gaps :
    ∃ l : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) * primeGap k)) atTop (𝓝 l) := by
  sorry

/--
Erdős [Er98] also conjectured that for every $c>0$ the series
$$\sum_{n=3}^\infty \frac{(-1)^n}{n(p_{n+1}-p_n)(\log\log n)^c}$$
converges. We start at $n=3$ so that $\log\log n$ is positive.
-/
@[category research open, AMS 11]
theorem erdos_15.variants.weighted_prime_gaps :
    ∀ c > (0 : ℝ), ∃ l : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 3) / ((k + 3 : ℝ) * primeGap (k + 2) *
        Real.log (Real.log (k + 3)) ^ c)) atTop (𝓝 l) := by
  sorry

-- TODO: Formalize divergence without the factor n and absolute convergence for c > 2.

end Erdos15
