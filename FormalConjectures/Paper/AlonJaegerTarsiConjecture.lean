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
# The Alon–Jaeger–Tarsi conjecture (1981 / 1989)

*References:*
* [Ja81] Jaeger, F. (1981). "On graphic-minimal spaces." *Ann. Discrete Math.* 8, pp. 123–126.
* [AT89] Alon, N. and Tarsi, M. (1989). "A nowhere-zero point in linear mappings."
  *Combinatorica* 9(4), pp. 393–395.
* [Al99] Alon, N. (1999). "Combinatorial Nullstellensatz."
  *Combin. Probab. Comput.* 8(1–2), pp. 7–29.
* [NP25] Nagy, J. and Pach, P. P. (2025). "The Alon–Jaeger–Tarsi conjecture via group ring
  identities." *J. Eur. Math. Soc.* (published online first, DOI 10.4171/JEMS/1640).

The Alon–Jaeger–Tarsi conjecture asserts that for every finite field $\mathbb{F}$ of size
at least $4$ and every nonsingular $n \times n$ matrix $A$ over $\mathbb{F}$, there exists
a nowhere-zero vector $x \in \mathbb{F}^n$ such that $Ax$ is also nowhere-zero.
Alon and Tarsi [AT89] proved the conjecture for all non-prime finite fields (whenever
$|\mathbb{F}| = p^k$ with $k \ge 2$), and Nagy and Pach [NP25] proved it for all finite
fields with $|\mathbb{F}| > 61$ and $|\mathbb{F}| \neq 79$. The conjecture remains open
for small prime fields $\mathbb{F}_p$ (starting with $p = 5$) in arbitrary dimension $n$.
-/

@[expose] public section

namespace AlonJaegerTarsiConjecture

/-- A vector `x : Fin n → F` is **nowhere-zero** if every coordinate is nonzero. -/
def NowhereZero {F : Type*} [Zero F] {n : ℕ} (x : Fin n → F) : Prop :=
  ∀ i : Fin n, x i ≠ 0

/-- A matrix `A : Matrix (Fin n) (Fin n) F` admits a **nowhere-zero pair** if there exists
a nowhere-zero vector `x` whose image `A *ᵥ x` is also nowhere-zero. -/
def HasNowhereZeroPair {F : Type*} [CommRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ x : Fin n → F, NowhereZero x ∧ NowhereZero (A.mulVec x)

/--
**The Alon–Jaeger–Tarsi conjecture (1981 / 1989).**

For every finite field $\mathbb{F}$ with $|\mathbb{F}| \ge 4$ and every nonsingular
$n \times n$ matrix $A$ over $\mathbb{F}$, there exists a vector $x \in \mathbb{F}^n$
such that neither $x$ nor $Ax$ has a zero coordinate.
-/
@[category research open, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture :
    ∀ (F : Type) [Field F] [Fintype F], 4 ≤ Fintype.card F →
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), IsUnit A.det → HasNowhereZeroPair A := by
  sorry

/--
**Prime-field form of the Alon–Jaeger–Tarsi conjecture.**

Because Alon and Tarsi [AT89] established the conjecture for all non-prime finite fields,
the open heart of the conjecture is the case of prime fields $\mathbb{F}_p$ with $p \ge 5$.
-/
@[category research open, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.prime_field :
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod p)),
        IsUnit A.det → HasNowhereZeroPair A := by
  sorry

/--
**The $\mathbb{F}_5$ case of the Alon–Jaeger–Tarsi conjecture.**

The smallest open field for the Alon–Jaeger–Tarsi conjecture is $\mathbb{F}_5$.
-/
@[category research open, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.f5 :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 5)),
      IsUnit A.det → HasNowhereZeroPair A := by
  sorry

/-- Sanity check: in dimension $0$, every $0 \times 0$ matrix vacuously has a nowhere-zero pair. -/
@[category test, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.dim_zero
    {F : Type*} [CommRing F] (A : Matrix (Fin 0) (Fin 0) F) :
    HasNowhereZeroPair A :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Sanity check: in dimension $1$, every nonsingular $1 \times 1$ matrix over any field
has a nowhere-zero pair, witnessed by $x = (1)$. -/
@[category test, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.dim_one
    {F : Type*} [Field F] (A : Matrix (Fin 1) (Fin 1) F) (hA : IsUnit A.det) :
    HasNowhereZeroPair A := by
  refine ⟨fun _ => 1, fun _ => one_ne_zero, fun i => ?_⟩
  fin_cases i
  have h0 : A 0 0 ≠ 0 := by
    simpa [Matrix.det_fin_one] using hA.ne_zero
  simpa [Matrix.mulVec, dotProduct] using h0

/-- Sanity check: the identity matrix of any dimension over any nontrivial ring has a
nowhere-zero pair, witnessed by the all-ones vector. -/
@[category test, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.identity_matrix
    {F : Type*} [CommRing F] [Nontrivial F] (n : ℕ) :
    HasNowhereZeroPair (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun _ => 1, fun _ => one_ne_zero, fun i => ?_⟩
  simp

/-- Sanity check: any nonsingular diagonal matrix over a field has a nowhere-zero pair,
witnessed by the all-ones vector. -/
@[category test, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.diagonal_matrix
    {F : Type*} [Field F] {n : ℕ} (d : Fin n → F)
    (hdet : IsUnit (Matrix.diagonal d).det) :
    HasNowhereZeroPair (Matrix.diagonal d) := by
  refine ⟨fun _ => 1, fun _ => one_ne_zero, fun i => ?_⟩
  rw [Matrix.mulVec_diagonal]
  have hprod : ∏ j : Fin n, d j ≠ 0 := by
    simpa [Matrix.det_diagonal] using hdet.ne_zero
  have hdi : d i ≠ 0 := fun h => hprod (Finset.prod_eq_zero (Finset.mem_univ i) h)
  simpa using hdi

/-- Sharpness of $|\mathbb{F}| \ge 4$: over $\mathbb{F}_3$, the nonsingular $2 \times 2$
matrix $\begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ has determinant $1 \neq 0$, yet
no nowhere-zero vector $x \in \mathbb{F}_3^2$ has $Ax$ nowhere-zero. -/
@[category test, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.sharpness_f3 :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 3), IsUnit A.det ∧ ¬ HasNowhereZeroPair A := by
  refine ⟨!![1, 1; 1, 2], ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    decide
  · rintro ⟨x, hx, hAx⟩
    have hx0 : x 0 ≠ 0 := hx 0
    have hx1 : x 1 ≠ 0 := hx 1
    have h0 : x 0 + x 1 ≠ 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hAx 0
    have h1 : x 0 + 2 * x 1 ≠ 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hAx 1
    have h3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases h3 (x 0) with h | h | h <;> rcases h3 (x 1) with h' | h' | h' <;>
      simp_all <;> first | exact h0 (by decide) | exact h1 (by decide)

end AlonJaegerTarsiConjecture
