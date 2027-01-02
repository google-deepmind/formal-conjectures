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

/-!
# Exponentials conjectures and theorems

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Four_exponentials_conjecture)

## Sharp five exponentials conjecture

*References:*
- M. Waldschmidt, *On the transcendence methods of Gel'fond and Schneider in several variables*,
  in *New Advances in Transcendence Theory* (Durham, 1986), Cambridge Univ. Press, 1988,
  pp. 375–398.
- [Wikipedia: Six exponentials theorem § Sharp six exponentials theorem](https://en.wikipedia.org/wiki/Six_exponentials_theorem#Sharp_six_exponentials_theorem)
-/

@[expose] public section

open Complex

namespace Exponentials

set_option linter.style.formal_proof_palomar false in
/--
**Four exponentials conjecture**
Let $x_0, x_1$ and $y_0, y_1$ be $\mathbb Q$-linearly independent pairs of complex numbers,
then some $e^{x_i y_j}$ is transcendental. Proved by OpenAI's Lean 4 formalisation
(December 2026), independently verified.
-/
@[category research solved, AMS 33, formal_proof using lean4 at
  "https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L31"]
theorem four_exponentials_conjecture (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y) :
    ∃ i j : Fin 2, Transcendental ℚ (exp (x i * y j)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The four exponential conjecture would imply that for any irrational number $t$,
at least one of the numbers $2^t$ and $3^t$ is transcendental. Proved by OpenAI's Lean 4
formalisation (December 2026), independently verified.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L37"]
theorem two_pow_three_pow_transcendental (t : ℝ) (h : Irrational t) :
    Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ) := by
  sorry

/-! ### Sharp five exponentials conjecture -/

/--
**Sharp five exponentials conjecture** (Waldschmidt, 1988).

Let $x_0, x_1 \in \mathbb{C}$ and $y_0, y_1 \in \mathbb{C}$ be two pairs of complex numbers,
each linearly independent over $\mathbb{Q}$, and let
$\alpha, \beta_{00}, \beta_{01}, \beta_{10}, \beta_{11}, \gamma \in \mathbb{C}$ be algebraic
numbers over $\mathbb{Q}$ with $\gamma \neq 0$. If the five numbers
$$e^{x_i y_j - \beta_{ij}} \quad (i, j \in \{0, 1\}) \qquad\text{and}\qquad e^{\gamma x_1 / x_0 - \alpha}$$
are all algebraic over $\mathbb{Q}$, then $x_i y_j = \beta_{ij}$ for all $i, j \in \{0, 1\}$ and
$\gamma x_1 = \alpha x_0$.
-/
@[category research open, AMS 11 33]
theorem sharp_five_exponentials_conjecture
    (x y : Fin 2 → ℂ) (β : Fin 2 → Fin 2 → ℂ) (α γ : ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hβ : ∀ i j, IsAlgebraic ℚ (β i j))
    (hα : IsAlgebraic ℚ α) (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0)
    (hexp : ∀ i j, IsAlgebraic ℚ (exp (x i * y j - β i j)))
    (hexp5 : IsAlgebraic ℚ (exp (γ * x 1 / x 0 - α))) :
    (∀ i j, x i * y j = β i j) ∧ γ * x 1 = α * x 0 := by
  sorry

/--
In particular, $\mathbb{Q}$-linear independence of $(x_0, x_1)$ guarantees $x_i \neq 0$, so the
quotient $\gamma x_1 / x_0$ in the conjecture never divides by zero.
-/
@[category test, AMS 11 33]
theorem linIndep_apply_ne_zero (x : Fin 2 → ℂ) (hx : LinearIndependent ℚ x) (i : Fin 2) :
    x i ≠ 0 :=
  hx.ne_zero i

/--
The sharp five exponentials conjecture implies the five exponentials theorem: if
$x_0, x_1$ and $y_0, y_1$ are $\mathbb{Q}$-linearly independent pairs of complex numbers and
$\gamma \neq 0$ is algebraic over $\mathbb{Q}$, then at least one of the five numbers
$e^{x_i y_j}$ ($i, j \in \{0, 1\}$) and $e^{\gamma x_1 / x_0}$ is transcendental over $\mathbb{Q}$.
-/
@[category test, AMS 11 33]
theorem sharp_five_exponentials_implies_five_exponentials
    (hSFE : ∀ (x y : Fin 2 → ℂ) (β : Fin 2 → Fin 2 → ℂ) (α γ : ℂ),
      LinearIndependent ℚ x → LinearIndependent ℚ y →
      (∀ i j, IsAlgebraic ℚ (β i j)) → IsAlgebraic ℚ α → IsAlgebraic ℚ γ → γ ≠ 0 →
      (∀ i j, IsAlgebraic ℚ (exp (x i * y j - β i j))) →
      IsAlgebraic ℚ (exp (γ * x 1 / x 0 - α)) →
      (∀ i j, x i * y j = β i j) ∧ γ * x 1 = α * x 0)
    (x y : Fin 2 → ℂ) (γ : ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    (∃ i j : Fin 2, Transcendental ℚ (exp (x i * y j))) ∨
      Transcendental ℚ (exp (γ * x 1 / x 0)) := by
  by_contra h
  push Not at h
  obtain ⟨h4, h5⟩ := h
  have h4' : ∀ i j, IsAlgebraic ℚ (exp (x i * y j - 0)) := by
    intro i j
    simpa [Transcendental] using h4 i j
  have h5' : IsAlgebraic ℚ (exp (γ * x 1 / x 0 - 0)) := by
    simpa [Transcendental] using h5
  have hres := hSFE x y (fun _ _ => 0) 0 γ hx hy
    (fun _ _ => isAlgebraic_zero) isAlgebraic_zero hγ hγ0 h4' h5'
  have h00 : x 0 * y 0 = 0 := hres.1 0 0
  rcases mul_eq_zero.mp h00 with hx0 | hy0
  · exact hx.ne_zero 0 hx0
  · exact hy.ne_zero 0 hy0

/--
The pair $(1, i\pi)$ is linearly independent over $\mathbb{Q}$.
-/
@[category test, AMS 11 33]
theorem linIndep_one_I_pi :
    LinearIndependent ℚ (![(1 : ℂ), Complex.I * (Real.pi : ℂ)]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : (g 0 : ℂ) + (g 1 : ℂ) * (Complex.I * (Real.pi : ℂ)) = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
  have hre : (g 0 : ℝ) = 0 := by
    have := congrArg Complex.re hsum
    simpa using this
  have him : (g 1 : ℝ) * Real.pi = 0 := by
    have := congrArg Complex.im hsum
    simpa using this
  fin_cases i
  · exact_mod_cast hre
  · have hg1 : (g 1 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right Real.pi_ne_zero
    exact_mod_cast hg1

/--
As noted by Waldschmidt, the sharp five exponentials conjecture implies the (currently open)
transcendence of $e^{\pi^2}$ over $\mathbb{Q}$, by taking $x = y = (1, i\pi)$, $\beta_{00} = 1$,
$\beta_{01} = \beta_{10} = \beta_{11} = \alpha = 0$, and $\gamma = 1$.
-/
@[category test, AMS 11 33]
theorem sharp_five_exponentials_implies_exp_pi_sq_transcendental
    (hSFE : ∀ (x y : Fin 2 → ℂ) (β : Fin 2 → Fin 2 → ℂ) (α γ : ℂ),
      LinearIndependent ℚ x → LinearIndependent ℚ y →
      (∀ i j, IsAlgebraic ℚ (β i j)) → IsAlgebraic ℚ α → IsAlgebraic ℚ γ → γ ≠ 0 →
      (∀ i j, IsAlgebraic ℚ (exp (x i * y j - β i j))) →
      IsAlgebraic ℚ (exp (γ * x 1 / x 0 - α)) →
      (∀ i j, x i * y j = β i j) ∧ γ * x 1 = α * x 0) :
    Transcendental ℚ (exp ((Real.pi : ℂ) ^ 2)) := by
  intro halg
  let z : Fin 2 → ℂ := ![(1 : ℂ), Complex.I * (Real.pi : ℂ)]
  let β : Fin 2 → Fin 2 → ℂ := ![![(1 : ℂ), 0], ![0, 0]]
  have hβ : ∀ i j, IsAlgebraic ℚ (β i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  have hIpi : IsAlgebraic ℚ (exp (Complex.I * (Real.pi : ℂ))) := by
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I]; exact isAlgebraic_one.neg
  have hneg : IsAlgebraic ℚ (exp (-((Real.pi : ℂ) ^ 2))) := by
    rw [Complex.exp_neg]; exact halg.inv
  -- Each of the five exponentials evaluates to `1`, `-1`, or `exp (-π²)`.
  have hexp : ∀ i j, IsAlgebraic ℚ (exp (z i * z j - β i j)) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [z, β] using isAlgebraic_one
    · simpa [z, β] using hIpi
    · simpa [z, β, mul_comm] using hIpi
    · have hsq : Complex.I * (Real.pi : ℂ) * (Complex.I * (Real.pi : ℂ)) =
          -((Real.pi : ℂ) ^ 2) := by ring_nf; simp [Complex.I_sq]
      simpa [z, β, hsq] using hneg
  have hexp5 : IsAlgebraic ℚ (exp ((1 : ℂ) * z 1 / z 0 - 0)) := by simpa [z] using hIpi
  have h01 := (hSFE z z β 0 1 linIndep_one_I_pi linIndep_one_I_pi hβ isAlgebraic_zero
    isAlgebraic_one one_ne_zero hexp hexp5).1 0 1
  simp [z, β, Complex.I_ne_zero, Real.pi_ne_zero] at h01

/--
The $\mathbb{Q}$-linear independence hypothesis on $x$ cannot be omitted: taking
$x = (1, 1)$, $y = (1, i\pi)$, $\beta_{00} = \beta_{10} = 1$, $\beta_{01} = \beta_{11} = 0$,
and $\alpha = \gamma = 1$ makes all five exponentials equal to $1$ or $-1$ (hence algebraic),
while $x_0 y_1 = i\pi \neq 0 = \beta_{01}$.
-/
@[category test, AMS 11 33]
theorem necessity_linearIndependent_x :
    ∃ (x y : Fin 2 → ℂ) (β : Fin 2 → Fin 2 → ℂ) (α γ : ℂ),
      LinearIndependent ℚ y ∧
      (∀ i j, IsAlgebraic ℚ (β i j)) ∧
      IsAlgebraic ℚ α ∧ IsAlgebraic ℚ γ ∧ γ ≠ 0 ∧
      (∀ i j, IsAlgebraic ℚ (exp (x i * y j - β i j))) ∧
      IsAlgebraic ℚ (exp (γ * x 1 / x 0 - α)) ∧
      ¬ ((∀ i j, x i * y j = β i j) ∧ γ * x 1 = α * x 0) := by
  refine ⟨![(1 : ℂ), 1], ![(1 : ℂ), Complex.I * (Real.pi : ℂ)],
    ![![(1 : ℂ), 0], ![(1 : ℂ), 0]], 1, 1, linIndep_one_I_pi, ?_,
    isAlgebraic_one, isAlgebraic_one, one_ne_zero, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · intro i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, one_mul, sub_self, Complex.exp_zero]
      exact isAlgebraic_one
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, sub_zero]
      rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      exact (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)).neg
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, sub_self, Complex.exp_zero]
      exact isAlgebraic_one
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, sub_zero]
      rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      exact (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)).neg
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, div_one,
      sub_self, Complex.exp_zero]
    exact isAlgebraic_one
  · rintro ⟨hxy, _⟩
    have h01 := hxy 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h01
    have hpi : (Real.pi : ℂ) = 0 := by
      rcases mul_eq_zero.mp h01 with hI | hpi
      · exact absurd hI Complex.I_ne_zero
      · exact hpi
    exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)

end Exponentials
