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
# Montgomery–Vaughan Conjecture on Dirichlet Character Sums

*References:*
- [MV77] H. L. Montgomery and R. C. Vaughan, *Exponential sums with multiplicative coefficients*,
  Inventiones Mathematicae **43** (1977), 69–82.
  [doi:10.1007/BF01390204](https://doi.org/10.1007/BF01390204)
- [GS07] A. Granville and K. Soundararajan, *Large character sums: pretentious characters and the
  Pólya–Vinogradov theorem*, Journal of the American Mathematical Society **20** (2007), 357–384.
  [pdf](https://dms.umontreal.ca/~andrew/PDF/pretentious.pdf#page=2)
- [Pal32] R. E. A. C. Paley, *A theorem on characters*, Journal of the London Mathematical Society
  **s1-7** (1932), 28–32.

For a nonprincipal Dirichlet character $\chi$ modulo $q$, the classical Pólya–Vinogradov
inequality gives
$$
  \left|\sum_{n=1}^{N} \chi(n)\right| \ll \sqrt{q}\,\log q,
$$
whereas Paley (1932) showed that there exist infinitely many quadratic characters $\chi \pmod q$
and integers $N$ with $\left|\sum_{n=1}^{N} \chi(n)\right| \gg \sqrt{q}\,\log\log q$.
Montgomery and Vaughan (1977) proved under the Generalized Riemann Hypothesis that for every
primitive Dirichlet character $\chi \pmod q$ ($q \ge 3$) and every $N$,
$$
  \left|\sum_{n=1}^{N} \chi(n)\right| \ll \sqrt{q}\,\log\log q,
$$
and it is conjectured to hold unconditionally.
-/

@[expose] public section

namespace MontgomeryVaughanCharacterSums

/-- The partial sum $\sum_{n=1}^{N} \chi(n)$ of a Dirichlet character $\chi \pmod q$,
reusing `DirichletCharacter.charSum`. -/
abbrev characterSum {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  DirichletCharacter.charSum χ 0 N

/-- **Montgomery–Vaughan Conjecture on Dirichlet Character Sums.**

There exists an absolute constant $C > 0$ such that for every modulus $q \ge 3$, every primitive
Dirichlet character $\chi \pmod q$, and every $N \in \mathbb{N}$,
$$
  \left|\sum_{n=1}^{N} \chi(n)\right| \le C \sqrt{q}\,\log(\log q).
$$
Proved under GRH by Montgomery and Vaughan (1977); unconditionally open. -/
@[category research open, AMS 11]
theorem montgomery_vaughan_character_sum_conjecture :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) (_ : 3 ≤ q) (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ N : ℕ,
        ‖characterSum χ N‖ ≤ C * Real.sqrt q * Real.log (Real.log q) := by
  sorry

/-- Sanity check: the empty character sum ($N = 0$) is $0$. -/
@[category test, AMS 11]
theorem characterSum_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    characterSum χ 0 = 0 :=
  DirichletCharacter.charSum_zero χ 0

/-- Sanity check: adding one term extends the character sum by $\chi(N + 1)$. -/
@[category test, AMS 11]
theorem characterSum_succ {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    characterSum χ (N + 1) = characterSum χ N + χ ((N + 1 : ℕ) : ZMod q) := by
  simpa [characterSum] using DirichletCharacter.charSum_succ χ 0 N

/-- Sanity check: trivial bound $\left|\sum_{n=1}^{N} \chi(n)\right| \le N$. -/
@[category test, AMS 11]
theorem norm_characterSum_le {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ‖characterSum χ N‖ ≤ N :=
  DirichletCharacter.norm_charSum_le χ 0 N

/-- Sanity check: the complete sum over one full period vanishes for any nonprincipal character. -/
@[category test, AMS 11]
theorem characterSum_period_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    characterSum χ q = 0 :=
  DirichletCharacter.charSum_period_eq_zero χ hχ 0

/-- Sanity check: for every $q \ge 3$, the conjectural scale $\sqrt{q}\,\log(\log q)$ is
strictly positive. -/
@[category test, AMS 11]
theorem sqrt_mul_log_log_pos {q : ℕ} (hq : 3 ≤ q) :
    0 < Real.sqrt q * Real.log (Real.log q) := by
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hlog_gt_one : 1 < Real.log q := by
    have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log q := Real.log_lt_log (Real.exp_pos 1) he
  have hloglog : 0 < Real.log (Real.log q) := Real.log_pos hlog_gt_one
  exact mul_pos hsqrt hloglog

end MontgomeryVaughanCharacterSums
