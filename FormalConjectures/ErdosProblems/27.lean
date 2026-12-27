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
# Erdős Problem 27

*References:*
* [erdosproblems.com/27](https://www.erdosproblems.com/27)
* [Er95] Erdős, P., *Some of my favourite problems in number theory, combinatorics, and
  geometry*. Resenhas (1995), p. 4.
* [FFKPY07] Filaseta, M., Ford, K., Konyagin, S., Pomerance, C. and Yu, G., *Sieving by large
  integers and covering systems of congruences*. J. Amer. Math. Soc. (2007).
  [arXiv:math/0507374](https://arxiv.org/abs/math/0507374)
-/

@[expose] public section

namespace Erdos27

/-- The natural numbers that satisfy none of the congruences $x \equiv a(n) \pmod{n}$ for
$n \in S$. -/
def uncovered (S : Finset ℕ) (a : ℕ → ℕ) : Set ℕ :=
  {x | ∀ n ∈ S, ¬ x ≡ a n [MOD n]}

/-- A finite set of distinct moduli `S` with residues `a` is an $\varepsilon$-almost covering
system if the set of integers that satisfy none of the congruences has density at most
$\varepsilon$. -/
def IsAlmostCovering (ε : ℝ) (S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ d ≤ ε, (uncovered S a).HasDensity d

@[category API, AMS 11]
theorem uncovered_empty (a : ℕ → ℕ) : uncovered ∅ a = Set.univ := by
  simp [uncovered]

/--
An $\varepsilon$-almost covering system is a set of congruences $a_i \pmod{n_i}$ for distinct
moduli $n_1 < \cdots < n_k$ such that the density of those integers which satisfy none of them
is at most $\varepsilon$.

Is there a constant $C > 1$ such that for every $\varepsilon > 0$ and $N \geq 1$ there is an
$\varepsilon$-almost covering system with $N \leq n_1 < \cdots < n_k \leq CN$?

The answer is no, as proved by Filaseta, Ford, Konyagin, Pomerance and Yu [FFKPY07].

The [pinned external Lean development](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos27.lean#L2157)
proves the negative result
using the density of the uncovered residues in a common period; periodicity identifies it with
natural density for the positive moduli used here.
-/
@[category research solved, AMS 11, question]
theorem erdos_27 : ¬ (∃ C > (1 : ℝ), ∀ ε > (0 : ℝ), ∀ N ≥ 1, ∃ (S : Finset ℕ) (a : ℕ → ℕ),
      (∀ n ∈ S, N ≤ n ∧ (n : ℝ) ≤ C * N) ∧ IsAlmostCovering ε S a) := by
  sorry

open Finset Filter in
/--
By a simple averaging argument, the moduli in $[m_1, m_2]$ have a choice of residues which forms
an $\varepsilon(m_1, m_2)$-almost covering system, where
$\varepsilon(m_1, m_2) = \prod_{m_1 \leq m \leq m_2} (1 - 1/m)$.
-/
@[category textbook, AMS 11]
theorem erdos_27.variants.averaging (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) :
    ∃ a : ℕ → ℕ, IsAlmostCovering (∏ m ∈ Finset.Icc m₁ m₂, (1 - 1 / (m : ℝ)))
      (Finset.Icc m₁ m₂) a := by
  classical
  have cover (X s : Finset ℕ) (hs : ∀ m ∈ s, 0 < m) :
      ∃ a, (X.filter (· ∈ uncovered s a)).card ≤ (∏ m ∈ s, (1 - 1 / (m : ℝ))) * X.card := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp [uncovered]⟩
    | @insert m s hm ih =>
      have hm₀ := hs m (mem_insert_self _ _)
      obtain ⟨a, ha⟩ := ih fun k hk => hs k (mem_insert_of_mem hk)
      let T := X.filter (· ∈ uncovered s a)
      obtain ⟨r, hr, h⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
        (s := T) (t := range m) (f := fun x => x % m) (b := (T.card : ℝ) / m)
        (fun x _ => mem_range.mpr (Nat.mod_lt x hm₀)) (nonempty_range_iff.mpr hm₀.ne')
        (by rw [card_range, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm₀.ne')])
      refine ⟨Function.update a m r, ?_⟩
      rw [prod_insert hm, mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
        (sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast hm₀))))
      have keep (k) (hk : k ∈ s) := Function.update_of_ne (ne_of_mem_of_not_mem hk hm) r a
      have cut : X.filter (· ∈ uncovered (insert m s) (Function.update a m r)) =
          T.filter (fun x => x % m ≠ r) := by
        simp +contextual [T, filter_filter, uncovered, Nat.ModEq, keep, and_comm,
          Nat.mod_eq_of_lt (mem_range.mp hr)]
      rw [cut, sub_mul, one_mul, div_mul_eq_mul_div, one_mul, le_sub_iff_add_le']
      exact (add_le_add_left h _).trans_eq (by
        exact_mod_cast T.card_filter_add_card_filter_not (fun x => x % m = r))
  let S := Icc m₁ m₂
  have hS (m) (hm : m ∈ S) : 0 < m := hm₁.trans (mem_Icc.mp hm).1
  let p := ∏ m ∈ S, m
  have hp : 0 < p := prod_pos hS
  obtain ⟨a, ha⟩ := cover (range p) S hS
  let U := fun x => x ∈ uncovered S a
  have per : Function.Periodic U p := fun x => by
    have hmod (m) (hm : m ∈ S) : p % m = 0 := Nat.mod_eq_zero_of_dvd (dvd_prod_of_mem id hm)
    simp +contextual [U, uncovered, Nat.ModEq, Nat.add_mod, hmod]
  let d := (Nat.count U p : ℝ) / p
  refine ⟨a, d, (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr ?_, ?_⟩
  · simpa only [Nat.count_eq_card_filter_range, card_range] using ha
  let err (n : ℕ) := |(Nat.count U n : ℝ) - n * d|
  have he : Function.Periodic err p := fun n => by
    simp [err, Nat.count_add', per.funext, add_mul, d, mul_div_cancel₀, hp.ne']
  obtain ⟨i, _, hi⟩ := (range p).exists_max_image err (nonempty_range_iff.mpr hp.ne')
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (err i)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := (he.map_mod_nat n).symm.le.trans (hi _ (mem_range.mpr (Nat.mod_lt n hp)))
  simpa [Real.dist_eq, div_sub' (show (n : ℝ) ≠ 0 by positivity), abs_div, U, err, Set.inter_def,
    Set.partialDensity, Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset, and_comm] using
    div_le_div_of_nonneg_right h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

end Erdos27
