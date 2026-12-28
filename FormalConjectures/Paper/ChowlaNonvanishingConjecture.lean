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
# Chowla's non-vanishing conjecture

Chowla conjectured that $L(1/2, \chi) \ne 0$ for every primitive quadratic Dirichlet character
$\chi$. A Dirichlet character is quadratic when $\chi^2 = 1$, equivalently when it takes only the
values $0$, $1$, and $-1$.

Soundararajan proved that $L(1/2, \chi_{8d}) \ne 0$ for at least $7/8$ of the odd square-free
positive integers $d$. Function-field analogues over $\mathbb{F}_q(T)$ have been proved in a
statistical form. The original conjecture over $\mathbb{Q}$ remains open.

*References:*
- [Ch65] S. Chowla, *The Riemann Hypothesis and Hilbert's Tenth Problem*, Gordon and Breach,
  New York, 1965.
- [So00] K. Soundararajan, *Nonvanishing of quadratic Dirichlet $L$-functions at $s = 1/2$*,
  Ann. of Math. **152** (2000), 447–488.
- [KPS26] P. Koymans, C. Pagano, and M. Shusterman, *Chowla's non-vanishing conjecture over
  $\mathbb{F}_q(T)$*, arXiv:2609.11855, 2026.
- [Sh26] Jiahe Shen, *Chowla's nonvanishing conjecture over global function fields of odd
  characteristic*, arXiv:2612.34089, 2026.
-/

@[expose] public section

namespace ChowlaNonvanishingConjecture

/-- A Dirichlet character with `χ ^ 2 = 1` takes only the values `0`, `1`, and `-1`. -/
@[category test, AMS 11]
theorem quadratic_char_values {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ^ 2 = 1)
    (a : ZMod N) : χ a = 0 ∨ χ a = 1 ∨ χ a = -1 :=
  (MulChar.isQuadratic_iff_sq_eq_one.mpr hχ) a

/-- A Dirichlet character with `χ ^ 2 = 1` is real-valued. -/
@[category test, AMS 11]
theorem quadratic_char_real {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ^ 2 = 1)
    (a : ZMod N) : (χ a).im = 0 := by
  rcases quadratic_char_values χ hχ a with h | h | h <;> simp [h]

/-- The principal character modulo `1` is primitive and quadratic. -/
@[category test, AMS 11]
theorem isPrimitive_one_mod_one :
    (1 : DirichletCharacter ℂ 1).IsPrimitive ∧ (1 : DirichletCharacter ℂ 1) ^ 2 = 1 :=
  ⟨DirichletCharacter.isPrimitive_one_level_one, by simp⟩

/-- The Dirichlet `L`-function of the principal character modulo `1` is the Riemann zeta
function. -/
@[category test, AMS 11]
theorem LFunction_one_mod_one_half :
    (1 : DirichletCharacter ℂ 1).LFunction (1 / 2) = riemannZeta (1 / 2) := by
  rw [DirichletCharacter.LFunction_modOne_eq]

/-- A Dirichlet `L`-function does not vanish to the right of the line `Re s = 1`. -/
@[category test, AMS 11]
theorem LFunction_ne_zero_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : χ.LFunction s ≠ 0 := by
  refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr ?_) hs.le
  intro h
  have : s.re = 1 := by rw [h, Complex.one_re]
  linarith

/--
Chowla's non-vanishing conjecture. If `χ` is a primitive quadratic Dirichlet character, then
`L(1/2, χ) ≠ 0`.
-/
@[category research open, AMS 11]
theorem chowla_nonvanishing_conjecture :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → χ ^ 2 = 1 → χ.LFunction (1 / 2) ≠ 0 := by
  sorry

end ChowlaNonvanishingConjecture
