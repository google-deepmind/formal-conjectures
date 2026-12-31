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
# Erdős Problem 242

*References:*
- [erdosproblems.com/242](https://www.erdosproblems.com/242)
- [Si56] Sierpiński, W., Sur les décompositions de nombres rationnels en fractions primaires.
  Mathesis (1956), 16--32.
- [Mo69] Mordell, L. J., Diophantine equations. Pure and Applied Mathematics 30,
  Academic Press (1969), p. 288.
- [BlEl22] Bloom, T. F. and Elsholtz, C., Egyptian fractions. Nieuw Arch. Wiskd. (5) 23
  (2022), no. 4, 237--245.
-/

@[expose] public section

open scoped Topology

namespace Erdos242

/--
For every $n>2$ there exist distinct integers $1 ≤ x < y < z$
such that $\frac 4 n = \frac 1 x + \frac 1 y + \frac 1 z$.
-/
@[category research open, AMS 11]
theorem erdos_242 (n : ℕ) (hn : 2 < n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  sorry

/--
The even case of the Erdős–Straus conjecture: if $n > 2$ is even, write $n = 2k$;
then $x = k$, $y = k + 1$, $z = k(k + 1)$ satisfy $1 \leq x < y < z$ and
$\frac 4 n = \frac 1 x + \frac 1 y + \frac 1 z$, since
$\frac 1 k + \frac 1 {k+1} + \frac 1 {k(k+1)} = \frac{2k+2}{k(k+1)} = \frac 2 k$.
The full conjecture remains open; this is a solved variant.
-/
@[category research solved, AMS 11]
theorem erdos_242.variants.even (n : ℕ) (hn : 2 < n) (he : Even n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨k, rfl⟩ := he
  have hk : 2 ≤ k := by omega
  refine ⟨k, k + 1, k * (k + 1), by omega, by omega, ?_, ?_⟩
  · nlinarith
  · have hk0 : (k : ℚ) ≠ 0 := by positivity
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℚ) * ((k : ℚ) + 1) ≠ 0 := mul_ne_zero hk0 hk1
    simp only [Nat.cast_add, Nat.cast_mul]
    field_simp
    ring

/--
Schinzel conjectured (see [Si56]) the generalisation that, for any fixed $a$, if $n$ is sufficiently
large in terms of $a$ then there exist distinct integers $1\leq x < y < z$ such that
$\frac{a}{n} = \frac{1}{x}+\frac{1}{y}+\frac{1}{z}.$
-/
@[category research open, AMS 11]
theorem erdos_242.variants.schinzel_generalization
    (a : ℕ) (ha : 0 < a) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  sorry

/--
Mordell [Mo69] showed that the Erdős–Straus conjecture holds for every $n > 2$ unless
$n \equiv 1, 121, 169, 289, 361$ or $529 \pmod{840}$.
-/
@[category research solved, AMS 11]
theorem erdos_242.variants.mordell (n : ℕ) (hn : 2 < n)
    (h : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  sorry

/--
Bloom and Elsholtz [BlEl22, Theorem 1]: the Erdős–Straus conjecture holds if and only if every
prime $p$ lies in one of the congruence classes $p \equiv -a/c \pmod{4acd - 1}$ for some
$a, c, d \geq 1$, or $p \equiv -(4c^2d + 1)/k \pmod{4cd}$ for some $c, d, k \geq 1$ with
$k \mid 4c^2d + 1$. Since $c$ is invertible modulo $4acd - 1$, the first condition says
$4acd - 1 \mid cp + a$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000088"]
theorem erdos_242.variants.bloom_elsholtz :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      ∀ p : ℕ, p.Prime →
        (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
        (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
          4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) := by
  sorry

end Erdos242
