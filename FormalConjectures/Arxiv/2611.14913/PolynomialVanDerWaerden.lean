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
# Four colour quadratic polynomial van der Waerden numbers

For a polynomial $P$ with $P(0) = 0$, the number $W(P; r)$ is the least $N$ such that every
$r$-colouring of $\{1, \dots, N\}$ has two distinct integers of the same colour whose difference
is a value of $P$ at an integer.

Kumthekar, Gasarch, Regli and Whitehouse show that the least constant $C_4$ with
$W(ex^2 + fx; 4) \le C_4(|e| + |f|) + 1$ for all nonzero $ex^2 + fx$ satisfies
$57 \le C_4 \le 64$, and ask for its value.

*References:*
- [arxiv/2611.14913](https://arxiv.org/abs/2611.14913)
  **Exact Values and Bounds for Four Color Quadratic Polynomial van der Waerden Numbers**
  by *Ishan Kumthekar, William Gasarch, William Regli and Ian Whitehouse*
-/

@[expose] public section

namespace Arxiv.«2611.14913»

/-- Every `r`-colouring of `N` consecutive integers has two distinct integers of the same
colour whose difference is a value of `P`. -/
def Forces (P : ℤ → ℤ) (r N : ℕ) : Prop :=
  ∀ c : Fin N → Fin r, ∃ u v : Fin N, u ≠ v ∧ c u = c v ∧ ∃ d : ℤ, (v : ℤ) - u = P d

/-- The polynomial van der Waerden number $W(P; r)$, equal to `⊤` if no `N` forces. -/
noncomputable def W (P : ℤ → ℤ) (r : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : Forces P r N), (N : ℕ∞)

/-- `C` is a linear coefficient for all four colour quadratic polynomial van der Waerden
numbers. -/
def IsLinearCoefficient (C : ℝ) : Prop :=
  ∀ e f : ℤ, e ≠ 0 ∨ f ≠ 0 →
    ∃ N : ℕ, Forces (fun d => e * d ^ 2 + f * d) 4 N ∧ (N : ℝ) ≤ C * (|(e : ℝ)| + |(f : ℝ)|) + 1

/-- With the linear polynomial $x$, four colours are forced at exactly five integers. -/
@[category test, AMS 5 11]
theorem forces_id : Forces id 4 5 ∧ ¬ Forces id 4 4 := by
  constructor
  · intro c
    obtain ⟨u, v, huv, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact ⟨u, v, huv, hc, _, rfl⟩
  · intro h
    obtain ⟨u, v, huv, hc, -⟩ := h _root_.id
    exact huv hc

/-- For the linear polynomial $x$ one has $W(x; 4) = 5$. -/
@[category test, AMS 5 11]
theorem W_id : W id 4 = 5 := by
  refine le_antisymm (iInf₂_le 5 forces_id.1) (le_iInf₂ fun N hN => ?_)
  by_contra h
  have hN4 : N ≤ 4 := by
    have : N < 5 := by exact_mod_cast not_le.mp h
    omega
  refine forces_id.2 fun c => ?_
  obtain ⟨u, v, huv, hc, d, hd⟩ := hN fun i => c (Fin.castLE hN4 i)
  exact ⟨Fin.castLE hN4 u, Fin.castLE hN4 v, fun e => huv (Fin.castLE_injective hN4 e), hc, d,
    by simpa using hd⟩

def optimal_coefficient.answer : ℝ := sorry

/-- What is the least $C_4$ such that $W(ex^2 + fx; 4) \le C_4(|e| + |f|) + 1$ for every
nonzero polynomial $ex^2 + fx$? -/
@[category research open, question value, AMS 5 11]
theorem optimal_coefficient :
    IsLeast {C : ℝ | IsLinearCoefficient C} optimal_coefficient.answer := by
  sorry

/-- Kumthekar, Gasarch, Regli and Whitehouse: the coefficient $64$ works. -/
@[category research solved, AMS 5 11]
theorem optimal_coefficient.variants.upper : IsLinearCoefficient 64 := by
  sorry

/-- No coefficient below $57$ works, since $W(x^2; 4) = 58$. -/
@[category research solved, AMS 5 11]
theorem optimal_coefficient.variants.lower : ∀ C : ℝ, IsLinearCoefficient C → 57 ≤ C := by
  sorry

end Arxiv.«2611.14913»
