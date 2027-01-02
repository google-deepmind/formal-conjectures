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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

/-!
# Dirichlet character sums over intervals

Shared definition `DirichletCharacter.charSum` for interval sums
$S_\chi(M, H) = \sum_{n = M + 1}^{M + H} \chi(n)$ of a Dirichlet character $\chi \pmod q$,
together with basic zero-length, step, norm-bound, and complete-period lemmas.
-/

@[expose] public section

namespace DirichletCharacter

/-- The Dirichlet character sum $S_\chi(M, H) = \sum_{n = M + 1}^{M + H} \chi(n)$. -/
def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (M H : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc M (M + H), χ (n : ZMod q)

/-- An empty character sum equals $0$. -/
lemma charSum_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) :
    charSum χ M 0 = 0 := by
  simp [charSum]

/-- Extending the interval by one adds $\chi(M + H + 1)$. -/
lemma charSum_succ {q : ℕ} (χ : DirichletCharacter ℂ q) (M H : ℕ) :
    charSum χ M (H + 1) = charSum χ M H + χ ((M + H + 1 : ℕ) : ZMod q) := by
  unfold charSum
  rw [show Finset.Ioc M (M + (H + 1)) = insert (M + H + 1) (Finset.Ioc M (M + H)) by
    ext x; simp [Finset.mem_Ioc]; omega]
  rw [Finset.sum_insert (by simp [Finset.mem_Ioc]), add_comm]

/-- Trivial triangle-inequality bound $|S_\chi(M, H)| \le H$. -/
lemma norm_charSum_le {q : ℕ} (χ : DirichletCharacter ℂ q) (M H : ℕ) :
    ‖charSum χ M H‖ ≤ H := by
  calc
    ‖charSum χ M H‖ ≤ ∑ n ∈ Finset.Ioc M (M + H), ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc M (M + H), (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ (n : ZMod q)
    _ = H := by simp

/-- The complete sum over any interval of length $q$ vanishes for every nonprincipal character
$\chi \pmod q$. -/
lemma charSum_period_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    charSum χ M q = 0 := by
  unfold charSum
  have hbij : ∑ n ∈ Finset.Ioc M (M + q), χ (n : ZMod q) = ∑ a : ZMod q, χ a := by
    refine Finset.sum_bij (fun n _ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      rw [Finset.mem_Ioc] at ha hb
      have hsub : (a : ℤ) ≡ (b : ℤ) [ZMOD q] := by
        rwa [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast]
      rw [Int.modEq_iff_dvd] at hsub
      obtain ⟨k, hk⟩ := hsub
      have hq : 0 < (q : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
      have hlt : -(q : ℤ) < (b : ℤ) - (a : ℤ) ∧ (b : ℤ) - (a : ℤ) < (q : ℤ) := by omega
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hlt_k | rfl | hgt_k
        · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
          linarith
        · rfl
        · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
          linarith
      subst hk0
      simp only [mul_zero] at hk
      omega
    · intro a _
      have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      let r : ℕ := (a - (M + 1 : ZMod q)).val
      refine ⟨M + 1 + r, ?_, ?_⟩
      · rw [Finset.mem_Ioc]
        have hr : r < q := ZMod.val_lt _
        omega
      · push_cast
        simp [r]
  rw [hbij]
  exact MulChar.sum_eq_zero_of_ne_one hχ

end DirichletCharacter
