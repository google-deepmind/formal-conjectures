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
# Erdős Problem 945

*References:*
 - [erdosproblems.com/945](https://www.erdosproblems.com/945)
 - [ErMi52] Erdős, P. and Mirsky, L., The distribution of values of the divisor function {$d(n)$}. Proc. London Math. Soc. (3) (1952), 257--271.
-/

@[expose] public section

open Filter Real Asymptotics

namespace Erdos945

abbrev τ  := fun (n : ℕ) => n.divisors.card

/--
Let $F(x)$ be the maximal $k$ such that there exist $n+1, \dots, n+k \le x$
with $τ(n+1), \dots, τ(n+k)$ all distinct, where $τ(m)$ counts the divisors of $m$. -/
noncomputable def F (x : ℝ) : ℕ :=
  sSup {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

-- Implementation note: we define a Prop here and below to be able to easily formulate
-- the equivalence between the two variants. Because the theorems have an unknown `answer` we
-- can't handle this with `type_of%`.
def Erdos945Prop : Prop := ∃ O : ℝ → ℝ, O =O[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x in atTop, F x ≤ log x ^ O x

/--
Is it true that $F(x) \leq (\log x)^{O(1)}$?
-/
@[category research open, question, AMS 11]
theorem erdos_945 : Erdos945Prop := by
  sorry

def Erdos945Constant : Prop :=
  ∃ C > (0 : ℝ),  ∀ᶠ x : ℝ in atTop,
    ∃ a b : ℕ, a ≠ b ∧
    ↑a ∈ Set.Icc x (x + log x ^ C) ∧
    ↑b ∈ Set.Icc x (x + log x ^ C) ∧
    τ a = τ b

/--
Is there a constant $C > 0$ such that, for all large $x$, every interval $[x, x+(\log x)C]$
contains two integers with the same number of divisors?
-/
@[category research open, question, AMS 11]
theorem erdos_945.variants.constant : Erdos945Constant := by
  sorry

@[category API, AMS 11]
private lemma F_bddAbove (x : ℝ) :
    BddAbove {k : ℕ | ∃ (n : ℕ), (n : ℝ) + (k : ℝ) ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ} := by
  refine ⟨⌊x⌋₊, ?_⟩
  rintro k ⟨n, hnk, _⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact (Nat.le_floor_iff (by linarith)).mpr (by linarith)

@[category API, AMS 11]
private lemma log_pow_le_self {N : ℕ} {x : ℝ}
    (hx1 : 1 ≤ x) (hlog : ((N + 2 : ℕ) : ℝ) ^ (N + 2) ≤ log x) :
    (log x) ^ (N + 1) ≤ x := by
  set M : ℕ := N + 2
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have ht : 0 ≤ log x := Real.log_nonneg hx1
  have hstep : log x / (M : ℝ) ≤ Real.exp (log x / (M : ℝ)) := by
    linarith [Real.add_one_le_exp (log x / (M : ℝ))]
  have hpow : (log x / (M : ℝ)) ^ M ≤ (Real.exp (log x / (M : ℝ))) ^ M :=
    pow_le_pow_left₀ (by positivity) hstep M
  rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hMpos.ne', Real.exp_log (by linarith)] at hpow
  have hMM_pos : (0 : ℝ) < (M : ℝ) ^ M := by positivity
  have h1 : (log x) ^ M ≤ x * (M : ℝ) ^ M := (div_le_iff₀ hMM_pos).mp hpow
  have h2 : (log x) ^ (N + 1) * (M : ℝ) ^ M ≤ (log x) ^ M := by
    have hm_eq : (log x) ^ M = (log x) ^ (N + 1) * log x := by simp [M, pow_succ]
    rw [hm_eq]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith

/--
The two ways of phrasing the conjecture are equivalent.
-/
@[category textbook, AMS 11]
theorem erdos_945.variants.equivalence : Erdos945Prop ↔ Erdos945Constant := by
  constructor
  · rintro ⟨O, hO, hF⟩
    obtain ⟨c, hc⟩ := hO.bound
    let N : ℕ := ⌈max c 1⌉₊
    have hcN : c ≤ (N : ℝ) := (le_max_left c 1).trans (Nat.le_ceil _)
    set C : ℝ := ((N + 1 : ℕ) : ℝ)
    refine ⟨C, by positivity, ?_⟩
    let L : ℝ := max (((N + 2 : ℕ) : ℝ) ^ (N + 2)) ((2 : ℝ) ^ N + 5)
    obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hc
    obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp hF
    refine Filter.eventually_atTop.mpr ⟨max 2 (max X1 (max X2 (Real.exp L))), fun x hx => ?_⟩
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxX1 : X1 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hxX2 : X2 ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
    have hxExp : Real.exp L ≤ x := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
    have hlog_ge : L ≤ log x := by
      rw [← Real.log_exp L]; exact Real.log_le_log (Real.exp_pos L) hxExp
    have hlog_ge1 : (((N + 2 : ℕ) : ℝ) ^ (N + 2)) ≤ log x := (le_max_left _ _).trans hlog_ge
    have hlog_ge2 : (2 : ℝ) ^ N + 5 ≤ log x := (le_max_right _ _).trans hlog_ge
    have hlog_ge5 : 5 ≤ log x := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
    have hlog_le_x : (log x) ^ (N + 1) ≤ x := log_pow_le_self (by linarith) hlog_ge1
    have hpowC : log x ^ C = (log x) ^ (N + 1) := Real.rpow_natCast (log x) (N + 1)
    let y : ℝ := x + log x ^ C
    have hy_ge_x : x ≤ y := by
      have : 0 ≤ log x ^ C := by rw [hpowC]; positivity
      linarith [show y = x + log x ^ C from rfl]
    have hy_le_sq : y ≤ x ^ 2 := by
      have hx2x : 2 * x ≤ x ^ 2 := by nlinarith
      have hy2x : y ≤ 2 * x := by dsimp [y]; rw [hpowC]; linarith
      linarith
    have hlogy_ge1 : 1 ≤ log y := by
      have : log x ≤ log y := Real.log_le_log (by linarith) hy_ge_x
      linarith
    have hlogy_le : log y ≤ 2 * log x := by
      have h1 : log y ≤ log (x ^ 2) := Real.log_le_log (by linarith) hy_le_sq
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hOy_le : O y ≤ (N : ℝ) := by
      have hnorm := hX1 y (hxX1.trans hy_ge_x)
      change ‖O y‖ ≤ c * ‖(1 : ℝ)‖ at hnorm
      rw [Real.norm_eq_abs, norm_one, mul_one] at hnorm
      exact (le_abs_self (O y)).trans (hnorm.trans hcN)
    have hFy_le : (F y : ℝ) ≤ (2 : ℝ) ^ N * (log x) ^ N := by
      have h1 := hX2 y (hxX2.trans hy_ge_x)
      have h2 : log y ^ O y ≤ log y ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogy_ge1 hOy_le
      rw [Real.rpow_natCast] at h2
      have h3 : (log y) ^ N ≤ (2 * log x) ^ N := pow_le_pow_left₀ (by linarith) hlogy_le N
      rw [mul_pow] at h3
      exact h1.trans (h2.trans h3)
    have hlogN_ge1 : 1 ≤ (log x) ^ N := one_le_pow₀ (by linarith)
    have hgap : (F y : ℝ) + 3 ≤ (log x) ^ (N + 1) := by
      have hmul : ((2 : ℝ) ^ N + 5) * (log x) ^ N ≤ log x * (log x) ^ N :=
        mul_le_mul_of_nonneg_right hlog_ge2 (by positivity)
      have hp1 : (log x) ^ (N + 1) = log x * (log x) ^ N := by rw [pow_succ, mul_comm]
      nlinarith
    let n : ℕ := ⌊x⌋₊
    let k : ℕ := F y + 1
    have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hnk_le_y : (n : ℝ) + (k : ℝ) ≤ y := by
      have hk_eq : (k : ℝ) = (F y : ℝ) + 1 := by dsimp [k]; push_cast; ring
      have hy_eq : y = x + (log x) ^ (N + 1) := by dsimp [y]; rw [hpowC]
      linarith
    have hnot_inj : ¬ (Set.Ioc n (n + k)).InjOn τ := by
      intro hinj
      have hk_le : k ≤ F y := le_csSup (F_bddAbove y) ⟨n, hnk_le_y, hinj⟩
      dsimp [k] at hk_le; omega
    unfold Set.InjOn at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, ha, b, hb, hτ, hab⟩ := hnot_inj
    refine ⟨a, b, hab, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hτ⟩
    · have ha1 : n + 1 ≤ a := ha.1
      have ha1r : (n : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha1
      linarith
    · have ha2r : (a : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast ha.2
      linarith
    · have hb1 : n + 1 ≤ b := hb.1
      have hb1r : (n : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb1
      linarith
    · have hb2r : (b : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hb.2
      linarith
  · rintro ⟨C, hCpos, hColl⟩
    obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hColl
    let Z0 : ℝ := max X0 3
    let z1 : ℕ := ⌈Z0⌉₊
    have hZ0_ge3 : 3 ≤ Z0 := le_max_right X0 3
    have hz1_ge_Z0 : Z0 ≤ (z1 : ℝ) := Nat.le_ceil Z0
    have hz1_ge_X0 : X0 ≤ (z1 : ℝ) := (le_max_left X0 3).trans hz1_ge_Z0
    let cNat : ℕ := ⌈C⌉₊
    let M : ℕ := cNat + 1
    refine ⟨fun _ => (M : ℝ), ?_, ?_⟩
    · refine Asymptotics.IsBigO.of_bound (M : ℝ) (Filter.Eventually.of_forall fun _ => ?_)
      change ‖((M : ℕ) : ℝ)‖ ≤ (M : ℝ) * ‖(1 : ℝ)‖
      rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg (Nat.cast_nonneg M)]
    · let B : ℝ := (z1 : ℝ) + log (z1 : ℝ) ^ C + 2
      refine Filter.eventually_atTop.mpr ⟨max (z1 : ℝ) (Real.exp (max B 3)), fun x hx => ?_⟩
      have hxz1 : (z1 : ℝ) ≤ x := (le_max_left _ _).trans hx
      have hxExp : Real.exp (max B 3) ≤ x := (le_max_right _ _).trans hx
      have hx_pos : 0 < x := by linarith
      have hlog_ge : max B 3 ≤ log x := by
        rw [← Real.log_exp (max B 3)]; exact Real.log_le_log (Real.exp_pos _) hxExp
      have hlog_geB : B ≤ log x := (le_max_left _ _).trans hlog_ge
      have hlog_ge3 : 3 ≤ log x := (le_max_right _ _).trans hlog_ge
      have hpowM : log x ^ (M : ℝ) = (log x) ^ M := Real.rpow_natCast (log x) M
      rw [hpowM]
      have hlogC_le : log x ^ C ≤ (log x) ^ cNat := by
        have h1 : log x ^ C ≤ log x ^ (cNat : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C)
        rwa [Real.rpow_natCast] at h1
      have hlogc_ge1 : 1 ≤ (log x) ^ cNat := one_le_pow₀ (by linarith)
      have hlogM_ge_C : 1 + log x ^ C ≤ (log x) ^ M := by
        have hm : (log x) ^ M = (log x) ^ cNat * log x := by simp [M, pow_succ]
        nlinarith
      have hlogM_ge_B : B ≤ (log x) ^ M := by
        have hm1 : log x ≤ (log x) ^ M := by
          simpa using pow_le_pow_right₀ (by linarith : 1 ≤ log x) (by omega : 1 ≤ M)
        exact hlog_geB.trans hm1
      have hFx_le : F x ≤ ⌊(log x) ^ M⌋₊ := by
        unfold F
        refine csSup_le ⟨0, 0, by simp; linarith, by simp [Set.InjOn]⟩ ?_
        rintro k ⟨n, hnk, hinj⟩
        refine (Nat.le_floor_iff (by positivity)).mpr ?_
        by_cases hnZ0 : Z0 ≤ ((n + 1 : ℕ) : ℝ)
        · by_cases hk0 : k = 0
          · subst hk0; simp; positivity
          · have hk1 : 1 ≤ k := by omega
            let z : ℝ := ((n + 1 : ℕ) : ℝ)
            have hz_ge_X0 : X0 ≤ z := (le_max_left X0 3).trans hnZ0
            have hz_le_x : z ≤ x := by
              have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              have : z = (n : ℝ) + 1 := by dsimp [z]; push_cast; ring
              linarith
            have hlogz_le : log z ^ C ≤ log x ^ C :=
              Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hz_le_x) hCpos.le
            obtain ⟨a, b, hab, ha, hb, hτ⟩ := hX0 z hz_ge_X0
            have ha_gt : n < a := by
              have hza : ((n + 1 : ℕ) : ℝ) ≤ (a : ℝ) := ha.1
              have : n + 1 ≤ a := Nat.cast_le.mp hza
              omega
            have hb_gt : n < b := by
              have hzb : ((n + 1 : ℕ) : ℝ) ≤ (b : ℝ) := hb.1
              have : n + 1 ≤ b := Nat.cast_le.mp hzb
              omega
            have hnot_both : ¬ (a ≤ n + k ∧ b ≤ n + k) := by
              rintro ⟨ha2, hb2⟩
              exact hab (hinj ⟨ha_gt, ha2⟩ ⟨hb_gt, hb2⟩ hτ)
            have hnk_lt : (n : ℝ) + (k : ℝ) ≤ z + log z ^ C := by
              by_cases ha2 : a ≤ n + k
              · have hb2 : n + k < b := by omega
                have hbr : (n : ℝ) + (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2.le
                exact hbr.trans hb.2
              · have har : (n : ℝ) + (k : ℝ) ≤ (a : ℝ) := by
                  have : n + k < a := by omega
                  exact_mod_cast this.le
                exact har.trans ha.2
            have hz_eq : z = (n : ℝ) + 1 := by dsimp [z]; push_cast; ring
            linarith
        · push Not at hnZ0
          have hn_lt_z1 : n < z1 := by
            have hlt : ((n + 1 : ℕ) : ℝ) < (z1 : ℝ) := hnZ0.trans_le hz1_ge_Z0
            have hle : n + 1 ≤ z1 := by exact_mod_cast hlt.le
            omega
          obtain ⟨a, b, hab, ha, hb, hτ⟩ := hX0 (z1 : ℝ) hz1_ge_X0
          have ha_gt : n < a := lt_of_lt_of_le hn_lt_z1 (by exact_mod_cast ha.1)
          have hb_gt : n < b := lt_of_lt_of_le hn_lt_z1 (by exact_mod_cast hb.1)
          have hnot_both : ¬ (a ≤ n + k ∧ b ≤ n + k) := by
            rintro ⟨ha2, hb2⟩
            exact hab (hinj ⟨ha_gt, ha2⟩ ⟨hb_gt, hb2⟩ hτ)
          have hnk_le_B : (n : ℝ) + (k : ℝ) ≤ B := by
            by_contra hgt
            push Not at hgt
            have ha2 : a ≤ n + k := by
              have har : (a : ℝ) ≤ (n : ℝ) + (k : ℝ) := by dsimp [B] at hgt; linarith [ha.2]
              exact_mod_cast har
            have hb2 : b ≤ n + k := by
              have hbr : (b : ℝ) ≤ (n : ℝ) + (k : ℝ) := by dsimp [B] at hgt; linarith [hb.2]
              exact_mod_cast hbr
            exact hnot_both ⟨ha2, hb2⟩
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
      exact (Nat.cast_le.mpr hFx_le).trans (Nat.floor_le (by positivity))


/--
Erdős and Mirsky [ErMi52] proved that $\frac{(\log x)^{1/2}}{\log\log x}\ll F(x)$.
-/
@[category research solved, AMS 11]
theorem erdos_945.variants.lower_bound :
    (fun (x : ℕ) => (log x).sqrt /(log x).log) =O[atTop] fun (n : ℕ) => (F n : ℝ) := by
  sorry

/--
Erdős and Mirsky [ErMi52] proved that $\log F(x) \ll \frac{(\log x)^{1/2}}{\log\log x}$.
-/
@[category research solved, AMS 11]
theorem erdos_945.variants.upper_bound :
    (fun (n : ℕ) => (F n : ℝ).log) =O[atTop] fun (x : ℕ) => (log x).sqrt /(log x).log := by
  sorry

-- TODO(firsching): add observations what follows from Cramér's conjecture and if every sufficient
-- interval contains a squarefree number.

end Erdos945
