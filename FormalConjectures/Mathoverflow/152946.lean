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
# Mathoverflow 152946: Prime exponents in divergent orbits of a multiplicative arithmetic map

For a positive integer $n = \prod_i p_i^{\alpha_i}$, define
$$f(n) = \prod_i \alpha_i p_i^{\alpha_i - 1}.$$
This file asks: if the iterates $f^{(k)}(n)$ tend to infinity as $k \to \infty$, must there be a
fixed prime $p$ such that the exponent of $p$ in $f^{(k)}(n)$ is unbounded?

*References:*
- [mathoverflow/152946](https://mathoverflow.net/questions/152946).
- [mathoverflow/142808](https://mathoverflow.net/questions/142808).
- [KoSo13] I. Kovács and D. Soltész, *A multiplicative variant arithmetic derivation* (2013),
  [PDF](https://math.bme.hu/~kovacsi/Pub/arithmetic_derivation_v04.pdf).
- Asked by [*István Kovács*](https://mathoverflow.net/users/40458/istv%c3%a1n-kov%c3%a1cs).
-/

@[expose] public section

namespace Mathoverflow152946

/-- The map sending $n = \prod_p p^{\alpha_p}$ to $\prod_p \alpha_p p^{\alpha_p - 1}$. -/
def f (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, n.factorization p * p ^ (n.factorization p - 1)

/-- If the iterates of $f$ starting at a positive integer $n$ tend to infinity, must some fixed
prime have unbounded exponents along the orbit? -/
@[category research open, question, AMS 11]
theorem mathoverflow_152946 :
    ∀ n : ℕ, 0 < n →
      Filter.Tendsto (fun k : ℕ => f^[k] n) Filter.atTop Filter.atTop →
        ∃ p : ℕ, p.Prime ∧ ∀ c : ℕ, ∃ k : ℕ, c < (f^[k] n).factorization p := by
  sorry

/-- For $n = 8 = 2^3$, we have $f(8) = 3 \cdot 2^2 = 12$. -/
@[category test, AMS 11]
theorem mathoverflow_152946.test_eight : f 8 = 12 := by
  unfold f
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.prime_two.factorization_pow]
  simp

end Mathoverflow152946
