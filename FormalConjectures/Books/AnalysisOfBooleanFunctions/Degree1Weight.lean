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
# Degree-1 Fourier weight of linear threshold functions

*Reference:*
- [O'D14] R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  Conjecture 5.3. [doi:10.1017/CBO9781139814782](https://doi.org/10.1017/CBO9781139814782)

We identify $\{-1, 1\}^n$ with $\mathbb{F}_2^n$, a bit $b$ standing for $(-1)^b$. The bound
$\mathbf{W}^{\le 1}[f] \ge 1/2$ for every linear threshold function $f$ is [O'D14, Theorem 5.2].
Majority functions show that $2/\pi$ would be best possible [O'D14, Exercise 2.22].
-/

@[expose] public section

open scoped BigOperators

namespace Books.AnalysisOfBooleanFunctions

variable {n : ℕ}

/--
The Fourier coefficient of $f : \mathbb{F}_2^n \to \mathbb{R}$ on $S \subseteq [n]$,
$$\hat{f}(S) = \mathbb{E}_x\Big[f(x) \prod_{i \in S} (-1)^{x_i}\Big],$$
for $x$ uniform on $\mathbb{F}_2^n$.
-/
noncomputable def fourierCoeff (f : 𝔽₂ n → ℝ) (S : Finset (Fin n)) : ℝ :=
  𝔼 x, f x * ∏ i ∈ S, (-1) ^ (x i).val

/--
The Fourier weight of $f$ at degrees at most $k$,
$\mathbf{W}^{\le k}[f] = \sum_{|S| \le k} \hat{f}(S)^2$.
-/
noncomputable def fourierWeightLE (k : ℕ) (f : 𝔽₂ n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n) with S.card ≤ k, fourierCoeff f S ^ 2

/--
$f$ is a linear threshold function: $f(x) = \operatorname{sgn}(a_0 + \sum_i a_i (-1)^{x_i})$ for
some $a_0, a_1, \dots, a_n \in \mathbb{R}$, where $\operatorname{sgn}(t) = 1$ for $t \ge 0$ and
$\operatorname{sgn}(t) = -1$ for $t < 0$.
-/
def IsLTF (f : 𝔽₂ n → ℝ) : Prop :=
  ∃ (a₀ : ℝ) (a : Fin n → ℝ), ∀ x, f x = if 0 ≤ a₀ + ∑ i, a i * (-1) ^ (x i).val then 1 else -1

/--
Every linear threshold function $f : \{-1, 1\}^n \to \{-1, 1\}$ satisfies
$\mathbf{W}^{\le 1}[f] \ge 2/\pi$.
-/
@[category research open, AMS 42 68]
theorem degree_1_weight_conjecture (f : 𝔽₂ n → ℝ) (hf : IsLTF f) :
    2 / Real.pi ≤ fourierWeightLE 1 f := by
  sorry

/-- The constant function $1$ is a linear threshold function. -/
@[category test, AMS 42 68]
theorem isLTF_one : IsLTF fun _ : 𝔽₂ n ↦ (1 : ℝ) :=
  ⟨1, 0, by simp⟩

/--
The constant function $1$ has $\hat{1}(\emptyset) = 1$ and $\hat{1}(S) = 0$ for $S \ne \emptyset$,
so $\mathbf{W}^{\le 1}[1] = 1$.
-/
@[category test, AMS 42 68]
theorem fourierWeightLE_one_one : fourierWeightLE 1 (fun _ : 𝔽₂ n ↦ (1 : ℝ)) = 1 := by
  have hS (S : Finset (Fin n)) : fourierCoeff (fun _ ↦ 1) S = if S = ∅ then 1 else 0 := by
    split_ifs with hS
    · simp [fourierCoeff, hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    -- Flipping the bit `i` changes the sign of the character.
    have hflip (x : 𝔽₂ n) : ∏ j ∈ S, (-1 : ℝ) ^ ((x + Pi.single i 1 : 𝔽₂ n) j).val =
        -∏ j ∈ S, (-1 : ℝ) ^ (x j).val := by
      have hrest : ∏ j ∈ S.erase i, (-1 : ℝ) ^ ((x + Pi.single i 1 : 𝔽₂ n) j).val =
          ∏ j ∈ S.erase i, (-1 : ℝ) ^ (x j).val :=
        Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, hrest, Pi.add_apply,
        Pi.single_eq_same]
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x i) with h | h <;>
        simp [h, show (1 : ZMod 2).val = 1 from rfl, show ((1 : ZMod 2) + 1).val = 0 from rfl]
    have h := Fintype.expect_equiv (Equiv.addRight (Pi.single i 1))
      (fun x : 𝔽₂ n ↦ ∏ j ∈ S, (-1 : ℝ) ^ ((x + Pi.single i 1 : 𝔽₂ n) j).val)
      (fun x ↦ ∏ j ∈ S, (-1 : ℝ) ^ (x j).val) fun _ ↦ rfl
    simp only [hflip, Finset.expect_neg_distrib] at h
    simp only [fourierCoeff, one_mul]
    linarith
  simp [fourierWeightLE, hS, Finset.sum_ite_eq']

end Books.AnalysisOfBooleanFunctions
