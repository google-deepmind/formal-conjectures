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
public import FormalConjectures.ErdosProblems.«512»

/-!
# Ben Green's Open Problem 83

The inverse Littlewood problem asks for the structure of finite sets of integers whose Fourier
$L^1$ norm is within a constant factor of the classical logarithmic lower bound. Green suggests
approximating their indicator functions by signed sums of indicators of arithmetic progressions.
We use the precise formulation in [BG26, Conjecture 6.1].

*References:*
- [Gr25] Ben Green, [100 open problems, Problem 83](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.83).
- [BG26] Thomas F. Bloom and Ben Green, [Remarks on the inverse Littlewood conjecture](https://doi.org/10.1093/qmath/haag016).
-/

@[expose] public section

open Filter
open scoped ExponentialSum

namespace Green83

/-- The exponential sum $\sum_{a\in A}e(a\theta)$, where $e(t)=\exp(2\pi i t)$. -/
noncomputable def fourierSum (A : Finset ℤ) (θ : ℝ) : ℂ :=
  ∑ a ∈ A, e (a * θ)

/-- The Fourier $L^1$ norm of the indicator of $A$, integrated over one period. -/
noncomputable def fourierL1 (A : Finset ℤ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, ‖fourierSum A θ‖

/-- A signed sum of indicator functions. A true value of `neg i` gives coefficient $-1$. -/
def signedSum {m : ℕ} (S : Fin m → Finset ℤ) (neg : Fin m → Bool) (x : ℤ) : ℤ :=
  ∑ i, if x ∈ S i then (if neg i then -1 else 1) else 0

/-- A pointwise decomposition of $1_A$ into at most $M$ signed progression indicators and at
most $M$ signed indicators of exceptional sets whose union has size at most $\delta |A|$.
Each progression has length at most $|A|$. -/
def HasDecomposition (A : Finset ℤ) (M : ℕ) (δ : ℝ) : Prop :=
  ∃ (m r : ℕ) (P : Fin m → Finset ℤ) (X : Fin r → Finset ℤ)
      (negP : Fin m → Bool) (negX : Fin r → Bool),
    m ≤ M ∧ r ≤ M ∧
    (∀ i, (P i : Set ℤ).IsAPOfLength ((P i).card : ℕ∞) ∧ (P i).card ≤ A.card) ∧
    ((Finset.univ.biUnion X).card : ℝ) ≤ δ * A.card ∧
    ∀ x : ℤ, (if x ∈ A then (1 : ℤ) else 0) = signedSum P negP x + signedSum X negX x

@[category test, AMS 11 42]
theorem fourierL1_empty : fourierL1 ∅ = 0 := by
  simp [fourierL1, fourierSum]

@[category API, AMS 11 42]
theorem fourierL1_singleton (a : ℤ) : fourierL1 {a} = 1 := by
  simp only [fourierL1, fourierSum, Finset.sum_singleton, additiveChar,
    Complex.norm_exp_ofReal_mul_I]
  simp

@[category API, AMS 11 42]
theorem fourierL1_le_card (A : Finset ℤ) : fourierL1 A ≤ (A.card : ℝ) := by
  have hc : Continuous (fun θ ↦ ‖fourierSum A θ‖) := by
    unfold fourierSum additiveChar
    fun_prop
  calc
    fourierL1 A ≤ ∫ _ in (0 : ℝ)..1, (A.card : ℝ) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable ..)
        (intervalIntegrable_const)
      intro θ _
      calc
        ‖fourierSum A θ‖ ≤ ∑ a ∈ A, ‖e (a * θ)‖ := norm_sum_le A _
        _ = _ := by
          simp only [additiveChar, Complex.norm_exp_ofReal_mul_I]
          simp
    _ = _ := by simp

/-- Can a set $A$ of $n$ integers with $\|\widehat{1_A}\|_1\le K\log n$ be described by a
bounded number of signed progression indicators up to an exceptional set of size $o_K(n)$?
In [BG26, Conjecture 6.1], the error itself is a bounded signed sum of indicators of finite
sets. The bound $M$ depends only on $K$, and the threshold for $n$ may also depend on $\delta$. -/
@[category research open, question, AMS 11 42]
theorem green_83 :
    ∀ K : ℝ, 0 < K → ∃ M : ℕ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℤ, A.card = n →
        fourierL1 A ≤ K * Real.log n → HasDecomposition A M δ := by
  sorry

/-- The classical Littlewood lower bound of McGehee–Pigno–Smith and Konyagin:
$\|\widehat{1_A}\|_1\ge c\log |A|$ for an absolute constant $c>0$. -/
@[category research solved, AMS 11 42]
theorem green_83.variants.littlewood :
    ∃ c > (0 : ℝ), ∀ (n : ℕ) (A : Finset ℤ), A.card = n →
      c * Real.log n ≤ fourierL1 A := by
  exact Erdos512.erdos_512

/-- For the interval $I_n=\{1,\ldots,n\}$ the Fourier norm is
$\|\widehat{1_{I_n}}\|_1=(4/\pi^2)\log n+O(1)$ [BG26, Section 1.2]. -/
@[category research solved, AMS 11 42]
theorem green_83.variants.interval_asymptotic :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      |fourierL1 (Finset.Icc (1 : ℤ) (n : ℤ)) - (4 / Real.pi ^ 2) * Real.log n| ≤ C := by
  sorry

/-- For fixed $K>0$ and $k\ge3$, every sufficiently large set of $n$ integers with
$\|\widehat{1_A}\|_1\le K\log n$ contains a $k$-term arithmetic progression
[BG26, Corollary 1.4]. -/
@[category research solved, AMS 11 42]
theorem green_83.variants.contains_progression (K : ℝ) (hK : 0 < K) (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℤ, A.card = n → fourierL1 A ≤ K * Real.log n →
      ∃ P : Finset ℤ, P ⊆ A ∧ (P : Set ℤ).IsAPOfLength (k : ℕ∞) := by
  sorry

end Green83
