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
- H. L. Montgomery and R. C. Vaughan, *Exponential sums with multiplicative coefficients*,
  Inventiones Mathematicae 43 (1977), 69–82.
- A. Granville and K. Soundararajan, *Large character sums: pretentious characters and the
  Pólya–Vinogradov theorem*, Journal of the American Mathematical Society 20 (2007), 357–384.
- R. E. A. C. Paley, *A theorem on characters*, Journal of the London Mathematical Society
  s1-7 (1932), 28–32.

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

/-- The partial sum $\sum_{n=1}^{N} \chi(n)$ of a Dirichlet character $\chi \pmod q$. -/
def characterSum {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)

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
    characterSum χ 0 = 0 := by
  simp [characterSum]

/-- Sanity check: adding one term extends the character sum by $\chi(N + 1)$. -/
@[category test, AMS 11]
theorem characterSum_succ {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    characterSum χ (N + 1) = characterSum χ N + χ ((N + 1 : ℕ) : ZMod q) := by
  unfold characterSum
  rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
    ext x; simp [Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

/-- Sanity check: trivial bound $\left|\sum_{n=1}^{N} \chi(n)\right| \le N$. -/
@[category test, AMS 11]
theorem norm_characterSum_le {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ‖characterSum χ N‖ ≤ N := by
  calc
    ‖characterSum χ N‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ (n : ZMod q)
    _ = N := by simp

/-- Sanity check: the complete sum over one full period vanishes for any nonprincipal character. -/
@[category test, AMS 11]
theorem characterSum_period_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    characterSum χ q = 0 := by
  unfold characterSum
  have h1 : ∑ n ∈ Finset.Icc 1 q, χ (n : ZMod q) = ∑ n ∈ Finset.range q, χ (n : ZMod q) := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hIcc : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hRange : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext x; simp [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, hRange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp
  rw [h1]
  have h2 : ∑ n ∈ Finset.range q, χ (n : ZMod q) = ∑ a : ZMod q, χ a := by
    refine Finset.sum_bij (fun n _ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have := congr_arg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
    · intro a _
      exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
  rw [h2]
  exact MulChar.sum_eq_zero_of_ne_one hχ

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
