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
  let P := m₂.factorial
  have hP : 0 < P := Nat.factorial_pos _
  have avg (S : Finset ℕ) (hs : ∀ m ∈ S, 0 < m) :
      ∃ a, (Nat.count (· ∈ uncovered S a) P : ℝ) ≤ (∏ m ∈ S, (1 - 1 / (m : ℝ))) * P := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simpa using (Nat.count_le (· ∈ uncovered ∅ 0) (n := P))⟩
    | @insert m S hm ih =>
      have hn := hs m (by simp)
      obtain ⟨a, ha⟩ := ih fun n h => hs n (by simp [h])
      let T := (Finset.range P).filter (· ∈ uncovered S a)
      obtain ⟨r, hrm, h⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
        (s := T) (t := Finset.range m) (f := fun x => x % m) (b := (T.card : ℝ) / m)
        (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hn)) (Finset.nonempty_range_iff.mpr hn.ne')
        (by rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)])
      refine ⟨Function.update a m r, ?_⟩
      rw [Finset.prod_insert hm, mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
        (sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast hn))))
      have he : (Finset.range P).filter (· ∈ uncovered (insert m S) (Function.update a m r)) =
          T.filter (fun x => ¬ x % m = r) := by
        ext x
        simp [T, uncovered, Nat.ModEq, Function.update_apply]
        grind [Nat.mod_eq_of_lt]
      rw [Nat.count_eq_card_filter_range, he, Nat.count_eq_card_filter_range, sub_mul,
        one_mul, div_mul_eq_mul_div, one_mul, le_sub_iff_add_le']
      grw [h]
      exact_mod_cast (T.card_filter_add_card_filter_not (fun x => x % m = r)).le
  obtain ⟨a, ha⟩ := avg (Finset.Icc m₁ m₂) fun m h => hm₁.trans (Finset.mem_Icc.mp h).1
  let U := fun x => x ∈ uncovered (Finset.Icc m₁ m₂) a
  let d := (Nat.count U P : ℝ) / P
  refine ⟨a, d, (div_le_iff₀ (by positivity : (0 : ℝ) < P)).mpr ha, ?_⟩
  have hp : Function.Periodic U P := fun x => by
    simp only [U, uncovered, Set.mem_ofPred_eq, Nat.ModEq]
    congr! 4 with m hm
    exact Nat.add_modEq_left_iff.mpr (Nat.dvd_factorial (by grind) (Finset.mem_Icc.mp hm).2)
  let E (n : ℕ) := (Nat.count U n : ℝ) - n * d
  have he : Function.Periodic E P := fun n => by
    simp [E, Nat.count_add', hp.funext, d, add_mul, mul_div_cancel₀ _ (by positivity : (P : ℝ) ≠ 0)]
  have hf : (Set.range E).Finite :=
    ((Set.finite_Iio P).image E).subset (Set.range_subset_iff.mpr fun n =>
      ⟨n % P, Nat.mod_lt n hP, he.map_mod_nat n⟩)
  rw [Set.HasDensity, ← tendsto_sub_nhds_zero_iff]
  refine (tendsto_bdd_div_atTop_nhds_zero (f := E)
    (Filter.Eventually.of_forall fun n => hf.bddBelow.choose_spec (Set.mem_range_self n))
    (Filter.Eventually.of_forall fun n => hf.bddAbove.choose_spec (Set.mem_range_self n))
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  simp [E, Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset, Finset.coe_filter, U, and_comm,
    Set.partialDensity, Set.inter_def, sub_div, mul_div_cancel_left₀ d (by positivity : (n : ℝ) ≠ 0)]

end Erdos27
