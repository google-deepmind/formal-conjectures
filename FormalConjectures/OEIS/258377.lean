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
# O.g.f. with $A^2(z) = \frac{1}{1-z} \mathrm{BINOMIAL}(\mathrm{BINOMIAL}(A(z)))$

The o.g.f. $A(z) = \sum_{n \ge 0} a(n) z^n$, with $a(0) = 1$, satisfies
$$A^2(z) = \frac{1}{1-z} \mathrm{BINOMIAL}(\mathrm{BINOMIAL}(A(z))),$$
where $\mathrm{BINOMIAL}(F)(z) = \frac{1}{1-z} F\big(\frac{z}{1-z}\big)$ is the binomial transform.
Equivalently, $A^2(z) = \frac{1}{1-z} \cdot \frac{1}{1-2z} A\big(\frac{z}{1-2z}\big)$.

This is the case $N = 1$ of the type B functional equation
$$A^{N+1}(z) = \frac{1}{1-z} \mathrm{BINOMIAL}(\mathrm{BINOMIAL}(A(z)))^N,$$
a type B analog of a functional equation of Paul D. Hanna. A258378, A258379, A258380 and A258381
are the cases $N = 2, 3, 4, 5$.

*References:*
- [A258377](https://oeis.org/A258377), Peter Bala, 2015.
-/

@[expose] public section

namespace OeisA258377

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
theorem a_0 (A : ℚ⟦X⟧) (hA : IsSolution 1 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 0 = 1 := by
  have h := ha 0
  rw [coeff_zero_eq_constantCoeff_apply, hA.1] at h
  exact_mod_cast h.symm

@[category test, AMS 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution 1 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 1 = 3 := by
  sorry

@[category test, AMS 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution 1 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 2 = 13 := by
  sorry

@[category test, AMS 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution 1 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 3 = 79 := by
  sorry

@[category test, AMS 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution 1 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    a 4 = 649 := by
  sorry

/-- The two forms of the equation in the entry agree:
$\mathrm{BINOMIAL}(\mathrm{BINOMIAL}(A))^N = \frac{1}{(1-2z)^N} A^N(\frac{z}{1-2z})$.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem isSolution_iff (N : ℕ) (A : ℚ⟦X⟧) : IsSolution N A ↔ constantCoeff A = 1 ∧
    A ^ (N + 1) = (1 - X)⁻¹ * (1 - 2 * X)⁻¹ ^ N * (A ^ N).subst (X * (1 - 2 * X)⁻¹ : ℚ⟦X⟧) := by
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

/-- For every $N$, every $a(n)$ is odd.

Proved by Wentao Li, with AI assistance. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem odd (N : ℕ) (A : ℚ⟦X⟧) (hA : IsSolution N A) (a : ℕ → ℤ)
    (ha : ∀ n, coeff n A = a n) (n : ℕ) : Odd (a n) := by
  sorry

/-- For every $N$, every $k \ge 1$ and all $n \ge 0$: $a(n + 2^{k-1}) \equiv a(n) \pmod{2^k}$.

Proved by Wentao Li, with AI assistance. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem periodic (N : ℕ) (A : ℚ⟦X⟧) (hA : IsSolution N A) (a : ℕ → ℤ)
    (ha : ∀ n, coeff n A = a n) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    a (n + 2 ^ (k - 1)) ≡ a n [ZMOD 2 ^ k] := by
  sorry

/-- For every $N$ and $k \ge 1$, $a(n) \bmod 2^k$ is purely periodic with least period dividing
$2^{k-1}$.

Proved by Wentao Li, with AI assistance. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem leastPeriodMod_dvd (N : ℕ) (A : ℚ⟦X⟧) (hA : IsSolution N A) (a : ℕ → ℤ)
    (ha : ∀ n, coeff n A = a n) (k : ℕ) (hk : 1 ≤ k) :
    leastPeriodMod a (2 ^ k) ∣ 2 ^ (k - 1) := by
  sorry

/-- For every $N$, every $k \ge 3$ and all $n \ge 0$:
$a(n + 2^{k-2}) - a(n) \equiv 2^{k-2} \cdot 3N(N+1) \pmod{2^k}$.

Proved by Wentao Li, with AI assistance. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem shift_sub (N : ℕ) (A : ℚ⟦X⟧) (hA : IsSolution N A) (a : ℕ → ℤ)
    (ha : ∀ n, coeff n A = a n) (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    a (n + 2 ^ (k - 2)) - a n ≡ 2 ^ (k - 2) * (3 * N * (N + 1)) [ZMOD 2 ^ k] := by
  sorry

/-- For $k \ge 3$, the least period of $a(n) \bmod 2^k$ is exactly $2^{k-1}$ if and only if
$N \equiv 1, 2 \pmod 4$. So the period is $2^{k-1}$ for A258377 ($N = 1$), A258378 ($N = 2$) and
A258381 ($N = 5$), and a proper divisor of $2^{k-1}$ for A258379 ($N = 3$) and A258380 ($N = 4$).

Proved by Wentao Li, with AI assistance. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem leastPeriodMod_eq_iff (N : ℕ) (A : ℚ⟦X⟧) (hA : IsSolution N A) (a : ℕ → ℤ)
    (ha : ∀ n, coeff n A = a n) (k : ℕ) (hk : 3 ≤ k) :
    leastPeriodMod a (2 ^ k) = 2 ^ (k - 1) ↔ N % 4 = 1 ∨ N % 4 = 2 := by
  sorry

/--
"a(n) appears to be always odd. Calculation suggests that for k = 1,2,3,..., the sequence a(n)
(mod 2^k) is purely periodic with period 2^(k-1)."
- Peter Bala, Dec 06 2017.

Here $A$ is a solution of the type B equation with $N = 1$, and $a(n)$ are its coefficients.
"Period $2^{k-1}$" is read as least period exactly $2^{k-1}$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem conjecture (A : ℚ⟦X⟧) (hA : IsSolution 1 A) (a : ℕ → ℤ) (ha : ∀ n, coeff n A = a n) :
    (∀ n, Odd (a n)) ∧ ∀ k ≥ 1, leastPeriodMod a (2 ^ k) = 2 ^ (k - 1) := by
  sorry

/--
"For example, a(n) (mod 4) = (1,3,1,3,...) seems to be purely periodic with period 2 and a(n)
(mod 8) = (1,3,5,7,1,3,5,7,...) seems to be purely periodic with period 4 (both checked up to
n = 1000)."
- Peter Bala, Dec 06 2017.

Proved by Wentao Li, with AI assistance.
-/
@[category test, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000005"]
theorem conjecture_examples (A : ℚ⟦X⟧) (hA : IsSolution 1 A) (a : ℕ → ℤ)
    (ha : ∀ n, coeff n A = a n) :
    ((∀ n, (a n : ZMod 4) = ![1, 3] (Fin.ofNat 2 n)) ∧ leastPeriodMod a 4 = 2) ∧
    ((∀ n, (a n : ZMod 8) = ![1, 3, 5, 7] (Fin.ofNat 4 n)) ∧ leastPeriodMod a 8 = 4) := by
  sorry

end OeisA258377

end
