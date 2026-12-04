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
# G.f. $A(x)$ with $[x^{n-1}]\, A(x)^{n^2} = C_{n-1}\, n^n$ for $n \ge 1$

The sequence $a(n)$ is the coefficient sequence of the power series
$A(x) = \sum_{n \ge 0} a(n) x^n$ with
$$[x^{n-1}]\, A(x)^{n^2} = C_{n-1}\, n^n \quad \text{for } n \ge 1,$$
where $C_k = \frac{1}{k+1}\binom{2k}{k}$ is the $k$-th Catalan number (A000108).
The conditions at $n = 1$ and $n = 2$ force $a(0) = a(1) = 1$. The conditions determine
$A(x)$, and its coefficients are integers.

A171791, A263075 and A263190 have the same odd terms.

*References:*
- [A371673](https://oeis.org/A371673), Paul D. Hanna, 2024.
- [A000108](https://oeis.org/A000108), the Catalan numbers.
- [A003714](https://oeis.org/A003714), the Fibbinary numbers.
-/

@[expose] public section

namespace OeisA371673

open PowerSeries

/-- A number is Fibbinary (OEIS A003714) if its binary representation has no two adjacent
`1`s. -/
def Fibbinary (n : ℕ) : Prop := n &&& (n >>> 1) = 0

@[category test, AMS 11]
theorem fibbinary_five : Fibbinary 5 := by
  unfold Fibbinary
  decide

@[category test, AMS 11]
theorem not_fibbinary_three : ¬ Fibbinary 3 := by
  unfold Fibbinary
  decide

/-- $[x^{n-1}]\, A(x)^{n^2} = C_{n-1}\, n^n$ for $n \ge 1$, where $C_k$ is the $k$-th
Catalan number. -/
def IsSolution (A : ℚ⟦X⟧) : Prop :=
  ∀ n : ℕ, 1 ≤ n → coeff (n - 1) (A ^ (n ^ 2)) = ((catalan (n - 1) * n ^ n : ℕ) : ℚ)

@[category test, AMS 11]
theorem a_0 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 0 = 1 := by
  have h0 : coeff 0 A = 1 := by simpa using hA 1 le_rfl
  have h := ha 0
  rw [h0] at h
  exact_mod_cast h.symm

@[category test, AMS 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 1 = 1 := by
  have h0 : coeff 0 A = 1 := by simpa using hA 1 le_rfl
  have h1 : coeff 1 (A ^ 4) = 4 := by simpa using hA 2 (by norm_num)
  rw [coeff_one_pow, ← coeff_zero_eq_constantCoeff_apply, h0] at h1
  have h2 : coeff 1 A = 1 := by
    norm_num at h1
    linarith
  have h := ha 1
  rw [h2] at h
  exact_mod_cast h.symm

@[category test, AMS 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 2 = 2 := by
  sorry

@[category test, AMS 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 3 = 15 := by
  sorry

@[category test, AMS 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 4 = 284 := by
  sorry

/-- Exactly one $A(x) \in \mathbb{Q}[[x]]$ satisfies the defining conditions.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000111"]
theorem existsUnique : ∃! A : ℚ⟦X⟧, IsSolution A := by
  sorry

/-- The coefficients $a(n)$ of the solution are integers.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000111"]
theorem exists_int_coeff (A : ℚ⟦X⟧) (hA : IsSolution A) :
    ∃ a : ℕ → ℤ, ∀ n, coeff n A = a n := by
  sorry

/--
"Conjecture: a(n) is odd for n > 0 iff n = 2*A003714(k) + 1 for some k, where A003714 is the
Fibbinary numbers (integers whose binary representation contains no consecutive ones). See
A263075, A263190, and A171791."
- Paul D. Hanna, Apr 02 2024.

Proved by Wentao Li, with AI assistance. An earlier informal proof is in comment 120892 on
[OpenWitness post 10125](https://www.openwitness.net/p/10125#c120892) (October 25, 2026).
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000111"]
theorem conjecture (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n)
    (n : ℕ) (hn : 0 < n) : Odd (a n) ↔ ∃ f, Fibbinary f ∧ n = 2 * f + 1 := by
  sorry

end OeisA371673

end
