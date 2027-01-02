/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 410

*Reference:* [erdosproblems.com/410](https://www.erdosproblems.com/410)
-/

@[expose] public section

open ArithmeticFunction Filter

namespace Erdos410

/--
Let $σ_1(n) = σ(n)$, the sum of divisors function, and $σ_k(n) = σ(σ_{k-1}(n))$.

Is it true that $\lim_{k → ∞} σ_k(n)^{\frac 1 k} = ∞$?

This is problem (iii) from
Erdos, Granville, Pomerance, Spiro
"On the normal behavior of the iterates of some arithmetical functions"
(page 169 of the book "Analytic Number Theory", 1990).
-/
@[category research open, question, AMS 11]
theorem erdos_410 : ∀ n > 1,
    Tendsto (fun k : ℕ ↦ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  sorry

/--
Uniform superpolynomial lower bound for iterates of $\sigma$: for every $d \in \mathbb{N}$, there
exists $N \in \mathbb{N}$ depending only on $d$ such that $k^d < \sigma_k(n)$ for all $k \ge N$
and every integer $n > 1$.

This is a partial result toward `erdos_410`, which remains open. A Lean 4 formal proof (by Gabriel
Chan, developed and formalized with AI assistance) is registered as
[PALOMAR-2027-01-01-000245](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000245&version=1).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000245&version=1"]
theorem erdos_410.variants.uniform_superpolynomial :
    ∀ d : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ n > 1, k ^ d < (sigma 1)^[k] n := by
  sorry

end Erdos410
