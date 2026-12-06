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
# O.g.f. with $A^3(z) = \frac{1}{1-z} \mathrm{BINOMIAL}(\mathrm{BINOMIAL}(A(z)))^2$

The o.g.f. $A(z) = \sum_{n \ge 0} a(n) z^n$, with $a(0) = 1$, satisfies
$$A^3(z) = \frac{1}{1-z} \mathrm{BINOMIAL}(\mathrm{BINOMIAL}(A(z)))^2,$$
where $\mathrm{BINOMIAL}(F)(z) = \frac{1}{1-z} F\big(\frac{z}{1-z}\big)$ is the binomial transform.
Equivalently, $A^3(z) = \frac{1}{1-z} \cdot \frac{1}{(1-2z)^2} A^2\big(\frac{z}{1-2z}\big)$.

This is the case $N = 2$ of the type B functional equation
$$A^{N+1}(z) = \frac{1}{1-z} \mathrm{BINOMIAL}(\mathrm{BINOMIAL}(A(z)))^N.$$
A258377, the case $N = 1$, gives general remarks on this equation.

*References:*
- [A258378](https://oeis.org/A258378), Peter Bala, 2015.
-/

@[expose] public section

namespace OeisA258378

open PowerSeries

/-- The binomial transform $\mathrm{BINOMIAL}(F)(z) = \frac{1}{1-z} F(\frac{z}{1-z})$. -/
noncomputable def binomial (F : ℚ⟦X⟧) : ℚ⟦X⟧ := (1 - X)⁻¹ * F.subst (X * (1 - X)⁻¹ : ℚ⟦X⟧)

/-- The type B functional equation
$A^{N+1} = \frac{1}{1-z} \mathrm{BINOMIAL}(\mathrm{BINOMIAL}(A))^N$, with $A(0) = 1$.
Only $A(0) = 1$ is assumed. The equation then forces $a(1) = 2N + 1$, which matches the data. -/
def IsSolution (N : ℕ) (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 1 ∧ A ^ (N + 1) = (1 - X)⁻¹ * binomial (binomial A) ^ N

/-- The least period of $a(n) \bmod m$: the least $p > 0$ with $a(n + p) \equiv a(n) \pmod m$
for all $n \ge 0$, or $0$ if there is none. It is the minimal period of the sequence of residues
under the shift. So a positive value says that $a(n) \bmod m$ is purely periodic. -/
noncomputable def leastPeriodMod (a : ℕ → ℤ) (m : ℕ) : ℕ :=
  Function.minimalPeriod (fun s : ℕ → ZMod m => fun n => s (n + 1)) fun n => (a n : ZMod m)

@[category test, AMS 11]
theorem a_0 (A : ℚ⟦X⟧) (hA : IsSolution 2 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 0 = 1 := by
  have h := ha 0
  rw [coeff_zero_eq_constantCoeff_apply, hA.1] at h
  exact_mod_cast h.symm

@[category test, AMS 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution 2 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 1 = 5 := by
  sorry

@[category test, AMS 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution 2 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 2 = 37 := by
  sorry

@[category test, AMS 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution 2 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 3 = 385 := by
  sorry

@[category test, AMS 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution 2 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 4 = 5417 := by
  sorry

/-- For every $N$, exactly one $A \in \mathbb{Q}[[z]]$ with $A(0) = 1$ satisfies the type B
equation.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem existsUnique (N : ℕ) : ∃! A : ℚ⟦X⟧, IsSolution N A := by
  sorry

/-- The coefficients $a(n)$ of the solution are integers.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem exists_int_coeff (N : ℕ) (A : ℚ⟦X⟧) (hA : IsSolution N A) :
    ∃ a : ℕ → ℤ, ∀ n, coeff n A = a n := by
  sorry

/--
"a(n) appears to be of the form 4*m + 1. Calculation suggests that for k = 1,2,3,..., the
sequence a(n) (mod 2^k) is purely periodic with period length a divisor of 2^(k-1)."
- Peter Bala, Dec 06 2017.

Here $A$ is a solution of the type B equation with $N = 2$, and $a(n)$ are its coefficients.
"Period length" is read as least period. The theorem also states that the least period is exactly
$2^{k-1}$ for $k \ge 3$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem conjecture (A : ℚ⟦X⟧) (hA : IsSolution 2 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    (∀ n, a n ≡ 1 [ZMOD 4]) ∧ (∀ k ≥ 1, leastPeriodMod a (2 ^ k) ∣ 2 ^ (k - 1)) ∧
      ∀ k ≥ 3, leastPeriodMod a (2 ^ k) = 2 ^ (k - 1) := by
  sorry

/--
"For example, a(n) (mod 8) = (1, 5, 5, 1, 1, 5, 5, 1,...) seems to be purely periodic with
period length 4 and a(n) (mod 16) = (1, 5, 5, 1, 9, 13, 13, 9, 1, 5, 5, 1, 9, 13, 13, 9,...)
seems to be purely periodic with period length 8 (both checked up to n = 1000)."
- Peter Bala, Dec 06 2017.

Proved by Wentao Li, with AI assistance.
-/
@[category test, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem conjecture_examples (A : ℚ⟦X⟧) (hA : IsSolution 2 A) (a : ℕ → ℤ)
    (ha : ∀ n, coeff n A = a n) :
    ((∀ n, (a n : ZMod 8) = ![1, 5, 5, 1] (Fin.ofNat 4 n)) ∧ leastPeriodMod a 8 = 4) ∧
    ((∀ n, (a n : ZMod 16) = ![1, 5, 5, 1, 9, 13, 13, 9] (Fin.ofNat 8 n)) ∧
      leastPeriodMod a 16 = 8) := by
  sorry

end OeisA258378

end
