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
# G.f. $A(x)$ with $[x^{n-1}]\, 1/A(x)^{n^2} = 0$ for $n > 2$

The sequence $a(n)$ is the coefficient sequence of the power series
$A(x) = \sum_{n \ge 0} a(n) x^n$ with $a(0) = a(1) = 1$ and
$$[x^{n-1}]\, \frac{1}{A(x)^{n^2}} = 0 \quad \text{for } n > 2.$$
The conditions do not determine $a(0)$ and $a(1)$. The data and the PARI program of the entry
start with $a(0) = a(1) = 1$. With these values the conditions determine $A(x)$, and its
coefficients are integers.

A303562 and A303563 are defined in the same way, with the exponents $n^2 + n - 1$ and
$n^2 - n + 1$.

*References:*
- [A292877](https://oeis.org/A292877), Paul D. Hanna, 2017.
- [A003714](https://oeis.org/A003714), the Fibbinary numbers.
-/

@[expose] public section

namespace OeisA292877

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

/-- $a(0) = a(1) = 1$ and $[x^{n-1}]\, 1/A(x)^{n^2} = 0$ for $n > 2$. The conditions do not
determine $a(0)$ and $a(1)$, so their values are taken from the data. Since $A(0) = 1$,
`(A ^ k)⁻¹` is the inverse of $A(x)^k$ in $\mathbb{Q}[[x]]$. -/
def IsSolution (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 1 ∧ coeff 1 A = 1 ∧ ∀ n : ℕ, 2 < n → coeff (n - 1) ((A ^ (n ^ 2))⁻¹) = 0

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
    a 2 = 5 := by
  sorry

@[category test, AMS 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 3 = 34 := by
  sorry

@[category test, AMS 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 4 = 273 := by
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
"Conjectures:
(1) a(2^n) is odd for n>=0."
- Paul D. Hanna, Sep 25 2017.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000111"]
theorem conjecture_1 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n)
    (n : ℕ) : Odd (a (2 ^ n)) := by
  sorry

/--
"(2) a(n) is odd iff n is a Fibbinary number: a(A003714(k)) is odd for k>=0."
- Paul D. Hanna, Sep 25 2017.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000111"]
theorem conjecture_2 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n)
    (n : ℕ) : Odd (a n) ↔ Fibbinary n := by
  sorry

/--
"(3) The number of odd terms between a(2^n) and a(2^(n+1)-1), inclusively, is
Fibonacci(n+1), for n>=0."
- Paul D. Hanna, Sep 25 2017.

Here Fibonacci$(n)$ is `Nat.fib n`, with `Nat.fib 0 = 0` and `Nat.fib 1 = 1`.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000111"]
theorem conjecture_3 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n)
    (n : ℕ) :
    ((Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)).filter fun k => Odd (a k)).card = Nat.fib (n + 1) := by
  sorry

end OeisA292877

end
