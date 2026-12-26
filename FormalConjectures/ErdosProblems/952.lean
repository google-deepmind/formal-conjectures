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
# Erdős Problem 952

*References:*
- [erdosproblems.com/952](https://www.erdosproblems.com/952)
- [Wikipedia](https://wikipedia.org/wiki/Gaussian_moat)
- [OAI26a] OpenAI, *Bounded-Step Walks on Gaussian Primes*. OpenAI Math Release preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Bounded-Step-Walks-on-Gaussian-Primes-September-26-2026/paper.pdf
- [KK26] K. Kitamura, *Erdős 952: binary form moat classification*.
  https://github.com/KitaKen1/erdos-952-binary-form-moat-classification (2026).
-/

@[expose] public section


namespace Erdos952

set_option linter.style.formal_proof_palomar false in
/--
Is there an infinite sequence of distinct Gaussian primes $x_1,x_2,\ldots$
such that $\lvert x_{n+1}-x_n\rvert \ll 1$?

No. This was disproved by an internal OpenAI model in September 2026 [OAI26a]; see the linked
Lean proof.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/GaussianMoat/Main.lean#L102"]
theorem erdos_952 :
  ¬ ∃ (x : ℕ → GaussianInt) (C : ℤ),
    Function.Injective x ∧
      ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C := by
  sorry

/--
Is there an integer $C$ such that for every $N$ there are distinct Gaussian primes
$x_0, \ldots, x_N$ with $(x_{n+1} - x_n).\mathrm{norm} < C$ for all $n < N$, where
$(a + bi).\mathrm{norm} = a^2 + b^2$?

The answer is no. This is a finite form of `erdos_952`: the first $N + 1$ terms of an infinite
sequence of distinct Gaussian primes with $\lvert x_{n+1} - x_n\rvert \ll 1$ have this property
for every $N$.

OpenAI [OAI26a, Theorem 1.1] proved the stronger statement that for every finite real $D$
there is $B_D$ such that every connected component of the graph on the Gaussian primes, with
an edge between distinct $z$ and $w$ when $\lvert z - w\rvert \le D$, has at most $B_D$
vertices. A Lean 4 proof of this variant is in [KK26].
-/
@[category research solved, question, AMS 11]
theorem erdos_952.variants.openai :
    ¬ ∃ C : ℤ, ∀ N : ℕ, ∃ x : ℕ → GaussianInt,
      Function.Injective x ∧
        ∀ n ≤ N, Prime (x n) ∧ (n < N → (x (n + 1) - x n).norm < C) := by
  sorry

end Erdos952
