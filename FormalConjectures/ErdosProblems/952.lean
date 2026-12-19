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
`FewPrimeFactors F r z` says that the value $F(z_{\mathrm{re}}, z_{\mathrm{im}})$ of the binary
form $F$ at the Gaussian integer $z$ is nonzero and has at most $r$ distinct prime divisors.
-/
def FewPrimeFactors (F : MvPolynomial (Fin 2) ℤ) (r : ℕ) (z : GaussianInt) : Prop :=
  let n := F.eval ![z.re, z.im]
  n ≠ 0 ∧ n.natAbs.primeFactors.card ≤ r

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

/--
Does there exist an irreducible homogeneous binary form $F \in \mathbb{Z}[X,Y]$ of degree
$d \ge 2$, an integer $r$, and an integer $C$ such that for every $N$ there are distinct
Gaussian integers $x_0, \ldots, x_N$ with $F$ nonzero at $x_n$ and taking there a value with
at most $r$ distinct prime divisors, and $(x_{n+1} - x_n).\mathrm{norm} < C$ for all
$n < N$?

The answer is no: for every such $F$, every $r$ and every step bound, the graph joining the
lattice points where $F$ is nonzero and takes a value with at most $r$ distinct prime divisors
has uniformly bounded finite component sizes [KK26, Theorem 2]. This generalises
`erdos_952.variants.openai`, the case $F = X^2 + Y^2$ and $r = 1$.
-/
@[category research solved, question, AMS 5 11]
theorem erdos_952.variants.generalized :
    ¬ ∃ (F : MvPolynomial (Fin 2) ℤ) (d r : ℕ) (C : ℤ),
      Irreducible F ∧ 2 ≤ d ∧ F.IsHomogeneous d ∧
        ∀ N : ℕ, ∃ x : ℕ → GaussianInt,
          Function.Injective x ∧
            ∀ n ≤ N, FewPrimeFactors F r (x n) ∧
              (n < N → (x (n + 1) - x n).norm < C) := by
  sorry

/--
Let $F \in \mathbb{Z}[X,Y]$ be nonzero and homogeneous of positive degree. There are an
integer $r$ and an integer $C$ such that for every $N$ there are distinct Gaussian integers
$x_0, \ldots, x_N$ with $F$ nonzero at $x_n$ and taking there a value with at most $r$
distinct prime divisors, and $(x_{n+1} - x_n).\mathrm{norm} < C$ for all $n < N$, if and only
if $F = c(aX + bY)^m$ for integers $c \ne 0$, $(a, b) \ne (0, 0)$ and $m \ge 1$.

This is [KK26, Theorem 3]: the binary forms that admit arbitrarily long walks are exactly
the powers of a linear form. It implies `erdos_952.variants.generalized`.
-/
@[category research solved, AMS 5 11]
theorem erdos_952.variants.classification :
    ∀ (F : MvPolynomial (Fin 2) ℤ) (d : ℕ), F ≠ 0 → 0 < d → F.IsHomogeneous d →
      ((∃ (r : ℕ) (C : ℤ), ∀ N : ℕ, ∃ x : ℕ → GaussianInt,
        Function.Injective x ∧
          ∀ n ≤ N, FewPrimeFactors F r (x n) ∧
            (n < N → (x (n + 1) - x n).norm < C)) ↔
        ∃ (c a b : ℤ) (m : ℕ), c ≠ 0 ∧ (a ≠ 0 ∨ b ≠ 0) ∧ 0 < m ∧
          F = MvPolynomial.C c *
            (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
             MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)) ^ m) := by
  sorry

end Erdos952
