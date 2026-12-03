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
# G.f. $A(x)$ with $[x^n]\, A(x)^{n^2+n+1} = 0$ for $n > 1$

The sequence $a(n)$ is the coefficient sequence of the power series
$A(x) = \sum_{n \ge 0} a(n) x^n$ with $a(0) = a(1) = 1$ and
$$[x^n]\, A(x)^{n^2+n+1} = 0 \quad \text{for } n > 1.$$
The conditions do not determine $a(0)$ and $a(1)$. The data and the PARI program of the entry
start with $a(0) = a(1) = 1$. With these values the conditions determine $A(x)$, and its
coefficients are integers.

*References:*
- [A230218](https://oeis.org/A230218), Paul D. Hanna, 2013.
-/

@[expose] public section

namespace OeisA230218

open PowerSeries

/-- $a(0) = a(1) = 1$ and $[x^n]\, A(x)^{n^2+n+1} = 0$ for $n > 1$. The conditions do not
determine $a(0)$ and $a(1)$, so their values are taken from the data. -/
def IsSolution (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 1 ∧ coeff 1 A = 1 ∧ ∀ n : ℕ, 1 < n → coeff n (A ^ (n ^ 2 + n + 1)) = 0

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
    a 2 = -3 := by
  sorry

@[category test, AMS 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 3 = 14 := by
  sorry

@[category test, AMS 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 4 = -85 := by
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
"for n>0, a(n) is odd iff n is a power of 2 (conjecture)."
- Paul D. Hanna, Oct 11 2013.

The entry states this conjecture in its formula section.

Proved by Wentao Li, with AI assistance. An earlier informal proof, which also shows that the
coefficients are integers, is in
[trureturing issue #27126](https://github.com/the-omega-institute/trureturing/issues/27126)
(November 6, 2026).
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000111"]
theorem conjecture (A : ℚ⟦X⟧) (hA : IsSolution A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n)
    (n : ℕ) (hn : 0 < n) : Odd (a n) ↔ ∃ k, n = 2 ^ k := by
  sorry

end OeisA230218

end
