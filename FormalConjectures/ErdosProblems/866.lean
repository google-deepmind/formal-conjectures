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
# Erdős Problem 866

*References:*
- [erdosproblems.com/866](https://www.erdosproblems.com/866)
- [CES75] Choi, S. L. G. and Erdős, P. and Szemerédi, E., Some additive and multiplicative problems
  in number theory. Acta Arith. (1975), 37--50.
- [vD26] van Doorn, W., [arXiv:2605.00040](https://arxiv.org/abs/2605.00040) (2026).
-/

@[expose] public section

namespace Erdos866

/--
Let $k \geq 3$ and let $g_k(N)$ be minimal such that if $A \subseteq \{1, \ldots, 2N\}$ has
$\lvert A\rvert \geq N + g_k(N)$ then there exist integers $b_1, \ldots, b_k$ such that all
$\binom{k}{2}$ pairwise sums are in $A$ (but the $b_i$ themselves need not be in $A$).
Erdős problem 866 asks to estimate $g_k(N)$.

As in [CES75] and [vD26] the $b_i$ are distinct; they may have any sign. Here `g k N` is the
least `t` such that every `A ⊆ {1, ..., 2N}` with `N + t ≤ |A|` admits an injective
`b : Fin k → ℤ` with `b i + b j ∈ A` for all `i ≠ j`.
-/
noncomputable def g (k N : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ A ⊆ Finset.Icc 1 (2 * N), N + t ≤ A.card →
    ∃ b : Fin k → ℤ, Function.Injective b ∧ ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j}

/--
The variant $h_k(N)$ of [vD26]: defined as `g k N`, except that the $b_i$ must be positive.
-/
noncomputable def h (k N : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ A ⊆ Finset.Icc 1 (2 * N), N + t ≤ A.card →
    ∃ b : Fin k → ℤ, Function.Injective b ∧ (∀ i, 0 < b i) ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j}

set_option linter.style.formal_proof_palomar false in
/--
For every odd prime power $q$ and every $N \geq q^3 - 2$,
$$g_7(N),\ h_7(N),\ g_8(N),\ h_8(N) \geq \frac{q(q-1)}{2} + 1.$$

The linked formal proof establishes the bound using a trace-form construction over
$\mathbb{F}_{q^3}$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/mnn31/erdos-lean/blob/6d565b2b8a2f2865492364e81f370280ffe6c1f3/ErdosLean/Erdos866.lean"]
theorem erdos_866.variants.lower_bound_prime_power (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q)
    (hN : q ^ 3 - 2 ≤ N) :
    q * (q - 1) / 2 + 1 ≤ g 7 N ∧ q * (q - 1) / 2 + 1 ≤ h 7 N ∧
      q * (q - 1) / 2 + 1 ≤ g 8 N ∧ q * (q - 1) / 2 + 1 ≤ h 8 N := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For every $N \geq 62$, each of $g_7(N), h_7(N), g_8(N), h_8(N)$ exceeds
$$\frac{(N+2)^{2/3}}{8} - \frac{(N+2)^{1/3}}{4} + 1.$$
In particular $g_7(N) \gg N^{2/3}$.

This follows from `erdos_866.variants.lower_bound_prime_power` applied to a prime
$p \in (x/2, x]$, $x = (N+2)^{1/3}$, which exists by Bertrand's postulate.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/mnn31/erdos-lean/blob/6d565b2b8a2f2865492364e81f370280ffe6c1f3/ErdosLean/Erdos866.lean"]
theorem erdos_866.variants.lower_bound_explicit (N : ℕ) (hN : 62 ≤ N) :
    (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < g 7 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < h 7 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < g 8 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < h 8 N := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For every odd prime power $q$ and every $N \geq 2(q^4 + q^3 + q^2 + q + 1) - 1$ there is
$A \subseteq \{1, \ldots, 2N\}$ with $\lvert A\rvert = N + q^3 + q^2$ such that no ten distinct
integers (of any sign) have all $45$ pairwise sums in $A$.

The linked formal proof constructs such a set using the norm-one subgroup of
$\mathbb{F}_{q^5}^{\times}$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/mnn31/erdos-lean/blob/6d565b2b8a2f2865492364e81f370280ffe6c1f3/ErdosLean/Erdos866G10.lean"]
theorem erdos_866.variants.ten_witness_free_set (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q)
    (hN : 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 1 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 (2 * N), A.card = N + q ^ 3 + q ^ 2 ∧
      ¬ ∃ b : Fin 10 → ℤ, Function.Injective b ∧
        ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For every odd prime power $q$ and every $N \geq 2(q^4 + q^3 + q^2 + q + 1) - 1$,
$$g_{10}(N),\ h_{10}(N),\ g_{11}(N),\ h_{11}(N) \geq q^3 + q^2 + 1.$$

This follows from `erdos_866.variants.ten_witness_free_set`, since positive witnesses are
witnesses and eleven witnesses contain ten.

-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/mnn31/erdos-lean/blob/6d565b2b8a2f2865492364e81f370280ffe6c1f3/ErdosLean/Erdos866G10.lean"]
theorem erdos_866.variants.g10_lower_bound_prime_power (q N : ℕ) (hq : IsPrimePow q)
    (hodd : Odd q) (hN : 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 1 ≤ N) :
    q ^ 3 + q ^ 2 + 1 ≤ g 10 N ∧ q ^ 3 + q ^ 2 + 1 ≤ h 10 N ∧
      q ^ 3 + q ^ 2 + 1 ≤ g 11 N ∧ q ^ 3 + q ^ 2 + 1 ≤ h 11 N := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For every $N \geq 4802$, each of $g_{10}(N), h_{10}(N), g_{11}(N), h_{11}(N)$ exceeds
$$\frac{\left((N/2)^{1/4} - 1\right)^3}{8}.$$
In particular $g_{10}(N) \gg N^{3/4}$.

This follows from `erdos_866.variants.g10_lower_bound_prime_power` applied to a prime
$p \in (y/2, y]$, $y = (N/2)^{1/4} - 1$, which exists by Bertrand's postulate.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/mnn31/erdos-lean/blob/6d565b2b8a2f2865492364e81f370280ffe6c1f3/ErdosLean/Erdos866G10.lean"]
theorem erdos_866.variants.g10_lower_bound_explicit (N : ℕ) (hN : 4802 ≤ N) :
    (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < g 10 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < h 10 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < g 11 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < h 11 N := by
  sorry

end Erdos866
