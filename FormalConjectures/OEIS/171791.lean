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
# G.f. $A(x)$ with $[x^n]\, A(x)^{(n+1)^2} = 0$ for $n > 1$

The sequence $a(n)$ is the coefficient sequence of the power series
$A(x) = \sum_{n \ge 0} a(n) x^n$ with $a(0) = a(1) = 1$ and
$$[x^n]\, A(x)^{(n+1)^2} = 0 \quad \text{for } n > 1.$$
These conditions determine $A(x)$, and its coefficients are integers.

A263075, A263190 and A371673 have the same odd terms.

*References:*
- [A171791](https://oeis.org/A171791), Paul D. Hanna, 2010.
- [A003714](https://oeis.org/A003714), the Fibbinary numbers.
-/

@[expose] public section

namespace OeisA171791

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

/-- $a(0) = a(1) = 1$ and $[x^n]\, A(x)^{(n+1)^2} = 0$ for $n > 1$. -/
def IsSolution (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 1 ∧ coeff 1 A = 1 ∧ ∀ n : ℕ, 1 < n → coeff n (A ^ ((n + 1) ^ 2)) = 0

@[category test, AMS 11]
theorem a_0 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 0 = 1 := by
  have h := ha 0
  rw [coeff_zero_eq_constantCoeff_apply, hA.1] at h
  exact_mod_cast h.symm

@[category test, AMS 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 1 = 1 := by
  have h := ha 1
  rw [hA.2.1] at h
  exact_mod_cast h.symm

@[category test, AMS 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 2 = -4 := by
  sorry

@[category test, AMS 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 3 = 25 := by
  sorry

@[category test, AMS 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 4 = -194 := by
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
"It appears that for k>0, a(k) is odd iff k = 2*A003714(n)+1 for n>=0, where A003714 is the
fibbinary numbers (integers whose binary representation contains no consecutive ones); this is
true for at least the first 520 terms. [See also A263190 and A263075.]"
- Paul D. Hanna, Oct 09 2013.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000111"]
theorem conjecture (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n)
    (n : ℕ) (hn : 0 < n) : Odd (a n) ↔ ∃ f, Fibbinary f ∧ n = 2 * f + 1 := by
  sorry

end OeisA171791

end
