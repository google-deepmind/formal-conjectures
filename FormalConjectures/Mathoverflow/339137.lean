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
public import FormalConjectures.GreensOpenProblems.«28»

/-!
# Mathoverflow 339137

Why do polynomials with coefficients 0,1
 like to have only factors with 0,1
 coefficients?

*Reference:* [mathoverflow/339137](https://mathoverflow.net/questions/339137)
asked by user [*Sil*](https://mathoverflow.net/users/136794/sil)
-/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace Mathoverflow339137

/--
The predicate that all coefficients of a polynomial are either zero or one.
`P.coeffs` is the finite set of all *nonzero* coefficients of the polynomial `P`.
So `IsZeroOne P` means that every nonzero coefficient of `P` is equal to 1.
Note that zero coefficients are not included in `P.coeffs`.
-/
def IsZeroOne (P : ℝ[X]) := P.coeffs ⊆ {1}

/-- `P` is self-reciprocal: `P.reverse = P`, i.e. palindromic at its own degree. -/
def IsPalindromic (P : ℝ[X]) : Prop := P.reverse = P

/-- The geometric (arithmetic-progression-uniform) polynomial
`geom d t = 1 + X^d + ⋯ + X^((t-1)·d)`; in particular `geom 1 k` is the all-ones
polynomial `1 + X + ⋯ + X^(k-1)`. -/
noncomputable def geom (d t : ℕ) : ℝ[X] := ∑ i ∈ Finset.range t, X ^ (d * i)

/-- A polynomial is 0-1 exactly when every nonzero coefficient is `1`. -/
@[category API, AMS 12]
lemma isZeroOne_iff (P : ℝ[X]) : IsZeroOne P ↔ ∀ n, P.coeff n ≠ 0 → P.coeff n = 1 := by
  constructor
  · intro hP n hn
    have hmem : P.coeff n ∈ P.coeffs := Polynomial.coeff_mem_coeffs hn
    simpa using hP hmem
  · intro hP c hc
    rcases Polynomial.mem_coeffs_iff.mp hc with ⟨n, hn, rfl⟩
    simpa using (hP n (Polynomial.mem_support_iff.mp hn))

/-- If every nonzero coefficient of `P` is nonnegative, then every coefficient is. -/
@[category API, AMS 12]
lemma coeffs_nonneg_of {P : ℝ[X]} (h : ∀ c ∈ P.coeffs, 0 ≤ c) : ∀ n, 0 ≤ P.coeff n := by
  intro n
  by_cases hn : P.coeff n = 0
  · simp [hn]
  · exact h _ (Polynomial.coeff_mem_coeffs hn)

/-- Coefficients of a 0-1 polynomial are at most `1`. -/
@[category API, AMS 12]
lemma coeff_le_one_of_IsZeroOne {R : ℝ[X]} (h : IsZeroOne R) : ∀ k, R.coeff k ≤ 1 := by
  intro k
  by_cases hk : R.coeff k = 0
  · simp [hk]
  · have h1 := ((isZeroOne_iff R).1 h k) hk
    rw [h1]

/-- Coefficients of a monic nonnegative factor of a 0-1 product lie in `[0, 1]`. -/
@[category API, AMS 12]
theorem coeffs_mem_Icc_of (P Q R : ℝ[X])
    (_hP : P.Monic) (hQ : Q.Monic)
    (hPn : ∀ c ∈ P.coeffs, 0 ≤ c) (hQn : ∀ c ∈ Q.coeffs, 0 ≤ c)
    (hR : R = P * Q) (hR01 : IsZeroOne R) :
    ∀ n, P.coeff n ∈ Set.Icc (0 : ℝ) 1 := by
  intro n
  have hPn' := coeffs_nonneg_of hPn
  have hQn' := coeffs_nonneg_of hQn
  refine ⟨hPn' n, ?_⟩
  have hsub : n + Q.natDegree - n = Q.natDegree := by omega
  have hterm0 : P.coeff n * Q.coeff (n + Q.natDegree - n)
      ≤ ∑ k ∈ Finset.range (n + Q.natDegree + 1), P.coeff k * Q.coeff (n + Q.natDegree - k) := by
    refine Finset.single_le_sum (f := fun k => P.coeff k * Q.coeff (n + Q.natDegree - k)) ?_ ?_
    · intro i _
      exact mul_nonneg (hPn' i) (hQn' _)
    · exact Finset.mem_range.mpr (by omega)
  have hterm : P.coeff n * Q.coeff Q.natDegree ≤ (P * Q).coeff (n + Q.natDegree) := by
    rw [Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (f := fun ij : ℕ × ℕ => P.coeff ij.1 * Q.coeff ij.2) (n + Q.natDegree)]
    dsimp
    simpa [hsub] using hterm0
  have hle : P.coeff n ≤ R.coeff (n + Q.natDegree) := by
    calc
      P.coeff n = P.coeff n * 1 := by ring
      _ = P.coeff n * Q.coeff Q.natDegree := by rw [hQ.coeff_natDegree]
      _ ≤ (P * Q).coeff (n + Q.natDegree) := hterm
      _ = R.coeff (n + Q.natDegree) := by rw [← hR]
  exact hle.trans (coeff_le_one_of_IsZeroOne hR01 _)

/-- Both monic nonnegative factors of a 0-1 product have coefficients in `[0, 1]`. -/
@[category research solved, AMS 12]
theorem mathoverflow_339137_coefficients_in_zero_one (P Q R : ℝ[X])
    (hP : P.Monic) (hQ : Q.Monic)
    (hPn : ∀ c ∈ P.coeffs, 0 ≤ c) (hQn : ∀ c ∈ Q.coeffs, 0 ≤ c)
    (hR : R = P * Q) (hR01 : IsZeroOne R) :
    (∀ n, P.coeff n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ n, Q.coeff n ∈ Set.Icc (0 : ℝ) 1) := by
  refine ⟨coeffs_mem_Icc_of P Q R hP hQ hPn hQn hR hR01, ?_⟩
  exact coeffs_mem_Icc_of Q P R hQ hP hQn hPn (by rw [hR, mul_comm]) hR01

/--
Let $P(x), Q(x) ∈ ℝ[x]$ be two monic polynomials with non-negative coefficients.
If $R(x) = P(x)Q(x)$ is a $0,1$ polynomial (coefficients only from $\{0,1\}$), then $P(x)$ and $Q(x)$
are also $0, 1$ polynomials.
-/
@[category research open, AMS 12]
theorem mathoverflow_339137 (P Q R : ℝ[X]) (hP: P.Monic) (hQ : Q.Monic)
    (hp : ∀ c ∈ P.coeffs, 0 ≤ c) (hq : ∀ c ∈ Q.coeffs, 0 ≤ c)
    (h : R = P * Q) (hR : IsZeroOne R) :
    IsZeroOne P ∧ IsZeroOne Q := by
  sorry

/--
Green's Open Problem 28 is the probabilistic reformulation of Mathoverflow 339137.

Suppose that $X, Y$ are two finitely-supported independent random variables taking integer values,
and such that $X + Y$ is uniformly distributed on its range. Are $X$ and $Y$ themselves uniformly
distributed on their ranges?

Mathematically, this equivalence is established via Probability Generating Functions (PGFs),
shifting the support to $\mathbb{N}$, and appropriately scaling the coefficients.
-/
@[category textbook, AMS 60, formal_proof using lean4 at
  "https://github.com/lefttosolve2/open-math-agents/blob/c74058345499a062db36b5cae304204e71fa674f/proofs/Mathoverflow339137.mathoverflow_339137_probabilistic.lean#L317"]
theorem mathoverflow_339137_probabilistic :
    type_of% Mathoverflow339137.mathoverflow_339137 ↔ type_of% Green28.green_28 := by
  sorry

/--
The palindromic case of Mathoverflow question 339137, settled by Luca Ghidelli in the
discussion: if monic $P,Q\in\mathbb{R}[x]$ with nonnegative coefficients satisfy
$R=P\cdot Q$ with $R$ palindromic (`R.reverse = R`) and with coefficients in $\{0,1\}$,
then $P$ and $Q$ have coefficients in $\{0,1\}$. In the linked formal development the
1937 Krasner–Ranulac theorem is derived from this result.
-/
@[category research solved, AMS 12, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000193"]
theorem mathoverflow_339137_palindromic_factorization (P Q R : ℝ[X])
    (hP : P.Monic) (hQ : Q.Monic)
    (hPn : ∀ c ∈ P.coeffs, 0 ≤ c) (hQn : ∀ c ∈ Q.coeffs, 0 ≤ c)
    (hR : R = P * Q) (hR01 : IsZeroOne R) (hRpal : IsPalindromic R) :
    IsZeroOne P ∧ IsZeroOne Q := by
  sorry

/--
The theorem of Marc Krasner and B. Ranulac (*C. R. Acad. Sci. Paris* 204 (1937)
397–399): if monic $P,Q\in\mathbb{R}[x]$ with nonnegative coefficients satisfy
$P\cdot Q=1+X+\dots+X^{k-1}$, then $P$ and $Q$ have coefficients in $\{0,1\}$.
In the linked formal development it is a corollary of
`mathoverflow_339137_palindromic_factorization`.
-/
@[category research solved, AMS 12, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000193"]
theorem mathoverflow_339137_krasner_ranulac (k : ℕ) (hk1 : 1 ≤ k) (P Q : ℝ[X])
    (hP : P.Monic) (hQ : Q.Monic)
    (hPn : ∀ c ∈ P.coeffs, 0 ≤ c) (hQn : ∀ c ∈ Q.coeffs, 0 ≤ c)
    (hPQ : P * Q = geom 1 k) :
    IsZeroOne P ∧ IsZeroOne Q := by
  sorry

end Mathoverflow339137
