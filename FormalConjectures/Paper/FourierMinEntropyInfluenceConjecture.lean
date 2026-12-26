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
# The Fourier min-entropy–influence conjecture

O'Donnell, Wright, and Zhou asked whether the Fourier min-entropy of every Boolean function is
bounded by a constant multiple of its total influence. This is the min-entropy weakening of the
Fourier entropy–influence conjecture. It is known for several restricted classes, including
monotone functions and read-once formulas, and remains open in general.

We identify $\{-1, 1\}^n$ with $\mathbb{F}_2^n$, a bit $b \in \mathbb{F}_2$ standing for $(-1)^b$,
reusing the shared Boolean Fourier API in `BooleanFourier`.

*References:*
* [OWZ11] R. O'Donnell, J. Wright, and Y. Zhou, *The Fourier entropy-influence conjecture for
  certain classes of Boolean functions*, ICALP 2011.
  [doi:10.1007/978-3-642-22006-7_28](https://doi.org/10.1007/978-3-642-22006-7_28)
* [ACK+21] S. Arunachalam, S. Chakraborty, M. Koucký, N. Saurabh, and R. de Wolf, *Improved bounds
  on Fourier entropy and min-entropy*, ACM Trans. Comput. Theory **13** (2021), Article 22.
  [doi:10.1145/3470861](https://doi.org/10.1145/3470861)
* [AKK22] S. Arunachalam, P. Kothari, and R. de Wolf, *On the Fourier min-entropy/influence
  conjecture*, 2022. [arXiv:2212.07713](https://arxiv.org/abs/2212.07713)
* [BS25] A. Biswas and P. Sarkar, *A lower bound on the constant in the Fourier
  min-entropy/influence conjecture*, Discrete Appl. Math. **364** (2025), 23–32.
  [doi:10.1016/j.dam.2024.12.012](https://doi.org/10.1016/j.dam.2024.12.012)
-/

@[expose] public section

open scoped BigOperators
open BooleanFourier

namespace FourierMinEntropyInfluenceConjecture

variable {n : ℕ}

/-- Combinatorial total influence: the average number of sensitive coordinates on $\mathbb{F}_2^n$. -/
noncomputable def combinatorialInfluence (f : 𝔽₂ n → ℝ) : ℝ :=
  𝔼 x : 𝔽₂ n, ∑ i : Fin n, if f x ≠ f (x + Pi.single i 1) then (1 : ℝ) else 0

/--
**The Fourier min-entropy–influence conjecture.**

There is a constant $C > 0$ such that every Boolean function has a Fourier coefficient satisfying
$\hat f(S)^2 \ge 2^{-C \mathbf{I}[f]}$.
-/
@[category research open, AMS 5 68]
theorem fourier_min_entropy_influence_conjecture :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (f : 𝔽₂ n → ℝ), IsBooleanFunc f →
        ∃ S : Finset (Fin n),
          Real.rpow 2 (-C * totalInfluence f) ≤ fourierCoeff f S ^ 2 := by
  sorry

/-- The constant function $1$ has total influence $0$ and satisfies the inequality with $S = \emptyset$. -/
@[category test, AMS 5]
theorem fmei_const_one (C : ℝ) :
    totalInfluence (fun _ : 𝔽₂ n => (1 : ℝ)) = 0 ∧
      ∃ S : Finset (Fin n),
        fourierCoeff (fun _ : 𝔽₂ n => (1 : ℝ)) S ^ 2 = 1 ∧
          Real.rpow 2 (-C * totalInfluence (fun _ : 𝔽₂ n => (1 : ℝ))) ≤
            fourierCoeff (fun _ : 𝔽₂ n => (1 : ℝ)) S ^ 2 := by
  refine ⟨?_, ∅, ?_, ?_⟩
  · simp [totalInfluence, fourierCoeff_const_one]
  · simp [fourierCoeff_const_one]
  · norm_num [totalInfluence, fourierCoeff_const_one]

/-- A parity function of weight $k$ has total influence $k$, and its Fourier mass is concentrated on one character. -/
@[category test, AMS 5]
theorem fmei_parity (T : Finset (Fin n)) (C : ℝ) (hC : 0 ≤ C) :
    totalInfluence (walshChar T) = T.card ∧
      fourierCoeff (walshChar T) T ^ 2 = 1 ∧
        Real.rpow 2 (-C * totalInfluence (walshChar T)) ≤
          fourierCoeff (walshChar T) T ^ 2 := by
  have hinf : totalInfluence (walshChar T) = T.card := by
    simp [totalInfluence, fourierCoeff_walshChar]
  have hcoeff : fourierCoeff (walshChar T) T ^ 2 = 1 := by
    simp [fourierCoeff_walshChar]
  refine ⟨hinf, hcoeff, ?_⟩
  rw [hcoeff, hinf]
  have hexp : -C * (T.card : ℝ) ≤ 0 := by
    have : 0 ≤ C * (T.card : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
    linarith
  have hpow : Real.rpow 2 (-C * (T.card : ℝ)) ≤ Real.rpow 2 0 :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  simpa using hpow

/-- The dictator on the first coordinate of a nonempty cube has total influence $1$. -/
@[category test, AMS 5]
theorem fmei_dictator :
    totalInfluence (walshChar ({0} : Finset (Fin (n + 1)))) = 1 := by
  simpa using (fmei_parity ({0} : Finset (Fin (n + 1))) 0 (by norm_num)).1

end FourierMinEntropyInfluenceConjecture
