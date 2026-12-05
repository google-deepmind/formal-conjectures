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
# Erdős Problem 820

*References:*
- [erdosproblems.com/820](https://www.erdosproblems.com/820)
- [Er74b] Erdős, P., *Remarks on some problems in number theory*. Math. Balkanica (1974),
  197-202.
- [OEIS A263647](https://oeis.org/A263647): the $n$ with $(2^n-1, 3^n-1) = 1$.
-/

@[expose] public section

open Filter

namespace Erdos820

/-- $H(n)$ is the smallest integer $l$ such that there is some $k < l$ with
$(k^n-1, l^n-1) = 1$.

We take $k$ and $l$ to be integers with $k \geq 2$, so that $k^n - 1 \geq 1$ for $n \geq 1$.
Smaller $k$ give degenerate values: over the integers $k = 0$ gives $(-1, l^n-1) = 1$, and $k = 1$
gives $(0, l^n-1) = l^n-1$, which is $1$ for $n = 1$, $l = 2$. Both would contradict the value
$H(1) = 3$ listed in the source.

For $n \geq 1$ the set is nonempty (see `Erdos820.H_spec`). For $n = 0$ it is empty, and
`H 0 = 0` by the `sInf ∅` convention; the only statement whose truth depends on `H 0` is
`Erdos820.H_eq_three_iff`, where both sides are false. -/
noncomputable def H (n : ℕ) : ℕ :=
  sInf {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}

/-- $K(n)$ is the smallest integer $k \geq 2$ such that $(k^n-1, 2^n-1) = 1$. As for
`Erdos820.H`, smaller $k$ are excluded because they give degenerate values.

For $n \geq 2$ the value $k = 2$ never works, and $k = 2^n - 1$ always works. For $n = 1$ we
get $K(1) = 2$, and for $n = 0$ the set is empty, so `K 0 = 0`. -/
noncomputable def K (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ Nat.Coprime (k ^ n - 1) (2 ^ n - 1)}

/-- For $n \geq 1$ the minimum defining $H(n)$ is attained: there is $k$ with $2 \leq k < H(n)$
and $(k^n-1, H(n)^n-1) = 1$. For $n \geq 2$, the pair $k = 2$, $l = 2^n - 1$ shows that the set
is nonempty. For $n = 1$, take $k = 2$, $l = 3$. -/
@[category API, AMS 11]
theorem H_spec {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ k < H n ∧ Nat.Coprime (k ^ n - 1) (H n ^ n - 1) := by
  have hne : {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}.Nonempty := by
    obtain rfl | hn2 := hn.eq_or_lt
    · exact ⟨3, 2, le_rfl, by norm_num, by decide⟩
    · have h4 : 4 ≤ 2 ^ n :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
      refine ⟨2 ^ n - 1, 2, le_rfl, by omega, ?_⟩
      have h1 : 1 ≤ (2 ^ n - 1) ^ n := Nat.one_le_pow _ _ (by omega)
      exact Nat.Coprime.coprime_dvd_left (dvd_pow_self _ (by omega))
        ((Nat.coprime_self_sub_right h1).2 (Nat.coprime_one_right _))
  exact Nat.sInf_mem hne

/-- $H(n) = 3$ if and only if $(2^n-1, 3^n-1) = 1$. This holds for every $n$, including
$n = 0$, where both sides are false. -/
@[category API, AMS 11]
theorem H_eq_three_iff (n : ℕ) : H n = 3 ↔ Nat.Coprime (2 ^ n - 1) (3 ^ n - 1) := by
  constructor
  · intro h
    have hne : {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}.Nonempty :=
      Nat.nonempty_of_pos_sInf (by unfold H at h; omega)
    have hmem : H n ∈ {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)} :=
      Nat.sInf_mem hne
    rw [h] at hmem
    obtain ⟨k, hk2, hk3, hk⟩ := hmem
    obtain rfl : k = 2 := by omega
    exact hk
  · intro h
    unfold H
    refine le_antisymm (Nat.sInf_le ⟨2, le_rfl, by norm_num, h⟩)
      (le_csInf ⟨3, 2, le_rfl, by norm_num, h⟩ ?_)
    rintro l ⟨k, hk2, hkl, -⟩
    omega

/-- The first values of $H(n)$, for $1 \leq n \leq 10$, are $3, 3, 3, 6, 3, 18, 3, 6, 3, 12$. -/
@[category test, AMS 11]
theorem H_one_to_ten :
    H 1 = 3 ∧ H 2 = 3 ∧ H 3 = 3 ∧ H 4 = 6 ∧ H 5 = 3 ∧ H 6 = 18 ∧ H 7 = 3 ∧ H 8 = 6 ∧
      H 9 = 3 ∧ H 10 = 12 := by
  have key : ∀ n m : ℕ, (∃ k, 2 ≤ k ∧ k < m ∧ Nat.Coprime (k ^ n - 1) (m ^ n - 1)) →
      (∀ l < m, ∀ k < l, 2 ≤ k → ¬ Nat.Coprime (k ^ n - 1) (l ^ n - 1)) → H n = m := by
    intro n m hm hlt
    unfold H
    refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ ?_)
    rintro l ⟨k, hk2, hkl, hk⟩
    by_contra! h
    exact hlt l h k hkl hk2 hk
  have three (n : ℕ) (h : Nat.Coprime (2 ^ n - 1) (3 ^ n - 1)) : H n = 3 :=
    (H_eq_three_iff n).2 h
  exact ⟨three 1 (by decide), three 2 (by decide), three 3 (by decide),
    key 4 6 ⟨5, by decide⟩ (by decide +kernel), three 5 (by decide),
    key 6 18 ⟨14, by decide⟩ (by decide +kernel), three 7 (by decide),
    key 8 6 ⟨5, by decide⟩ (by decide +kernel), three 9 (by decide),
    key 10 12 ⟨11, by decide⟩ (by decide +kernel)⟩

/--
Let $H(n)$ be the smallest integer $l$ such that there exists $k < l$ with $(k^n-1, l^n-1) = 1$.
Is it true that $H(n) = 3$ infinitely often? That is, is $(2^n-1, 3^n-1) = 1$ for infinitely
many $n$ (see `Erdos820.H_eq_three_iff`)?

The request to estimate $H(n)$ is open-ended and not formalised; the variants below state the
specific questions that are asked. See also Erdős Problem 770.
-/
@[category research open, question, AMS 11]
theorem erdos_820 : {n : ℕ | H n = 3}.Infinite := by
  sorry

/--
Is it true that there exists some constant $c > 0$ such that, for all $\epsilon > 0$,
$$
H(n) > \exp\left(n^{(c-\epsilon)/\log\log n}\right)
$$
for infinitely many $n$ and
$$
H(n) < \exp\left(n^{(c+\epsilon)/\log\log n}\right)
$$
for all large enough $n$?
-/
@[category research open, question, AMS 11]
theorem erdos_820.variants.log_log_exponent :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ),
      (∃ᶠ n : ℕ in atTop,
        Real.exp ((n : ℝ) ^ ((c - ε) / Real.log (Real.log (n : ℝ)))) < (H n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (H n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) := by
  sorry

namespace TwoPowUpperProof

open Finset BigOperators

/- Section 1: Elementary Real, Exponential, and Harmonic Inequalities -/

@[category API, AMS 11]
private lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h3 : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : 1 ≤ (1 - x) * Real.exp (2 * x) := le_trans h2 h3
  have hexp : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ hexp]
  linarith

@[category API, AMS 11]
private lemma harmonic_le_one_add_log :
    ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / i ≤ 1 + Real.log (m : ℝ) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hih := ih hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep :
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hratio_pos : 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
        have hexp : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))) := by
          have h := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
          have hEq : -(1 / ((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            push_cast
            field_simp
            ring
          linarith
        have hlog := Real.log_le_log hratio_pos hexp
        rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog
        linarith
      linarith

@[category API, AMS 11]
private lemma sum_inv_le_harmonic (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) :
    ∑ j ∈ J, (1 : ℝ) / j ≤ ∑ i ∈ Finset.Icc 1 J.card, (1 : ℝ) / i := by
  let e : Fin J.card ↪o ℕ := J.orderEmbOfFin rfl
  have he_ge : ∀ (k : ℕ) (hk : k < J.card), k + 1 ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact hJ _ (J.orderEmbOfFin_mem rfl ⟨0, hk⟩)
    | succ k ih =>
      intro hk
      have hk' : k < J.card := Nat.lt_of_succ_lt hk
      have hlt : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hle := ih hk'
      omega
  have hsum1 : ∑ j ∈ J, (1 : ℝ) / (j : ℝ) = ∑ i : Fin J.card, (1 : ℝ) / (e i : ℝ) := by
    have himg : (Finset.univ : Finset (Fin J.card)).image (fun i => e i) = J := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact J.orderEmbOfFin_mem rfl i
      · intro hx
        have hrange := Finset.range_orderEmbOfFin J rfl
        have hx' : x ∈ Set.range e := by rw [hrange]; exact hx
        exact hx'
    calc ∑ j ∈ J, (1 : ℝ) / (j : ℝ)
        = ∑ j ∈ (Finset.univ : Finset (Fin J.card)).image (fun i => e i), (1 : ℝ) / (j : ℝ) := by
          rw [himg]
      _ = ∑ i : Fin J.card, (1 : ℝ) / (e i : ℝ) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact e.injective hab
  have hsum2 : ∑ i : Fin J.card, (1 : ℝ) / (e i : ℝ) ≤
      ∑ i : Fin J.card, (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have hpos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (e i : ℝ) := Nat.cast_le.mpr (he_ge i.1 i.2)
    exact one_div_le_one_div_of_le hpos hle
  have hsum3 : ∑ i : Fin J.card, (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) =
      ∑ i ∈ Finset.Icc 1 J.card, (1 : ℝ) / (i : ℝ) := by
    rw [← Finset.sum_range (fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ))]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ h
      omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rfl
  linarith

/- Section 2: Combinatorial Bonferroni Lower Bound and Powerset Bounds -/

@[category API, AMS 11]
private lemma alternating_choose_sum {k : ℕ} (hk : 1 ≤ k) :
    ∀ L : ℕ, ∑ j ∈ Finset.range (L + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) =
      (-1 : ℝ) ^ L * (Nat.choose (k - 1) L : ℝ) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one]
    rw [Nat.choose_succ_succ]
    push_cast
    ring

@[category API, AMS 11]
private lemma bonferroni_pointwise {α : Type*} [DecidableEq α] (A : Finset α) (r : ℕ) :
    ∑ T ∈ A.powerset.filter (fun T => T.card ≤ 2 * r + 1), (-1 : ℝ) ^ T.card ≤
      if A = ∅ then 1 else 0 := by
  have hgroup :
      ∑ T ∈ A.powerset.filter (fun T => T.card ≤ 2 * r + 1), (-1 : ℝ) ^ T.card =
        ∑ j ∈ Finset.range (2 * r + 2), (-1 : ℝ) ^ j * (Nat.choose A.card j : ℝ) := by
    have hsplit : A.powerset.filter (fun T => T.card ≤ 2 * r + 1) =
        (Finset.range (2 * r + 2)).biUnion (fun j => A.powersetCard j) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · intro ⟨hsub, hcard⟩
        exact ⟨T.card, by omega, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, rfl⟩
        exact ⟨hsub, by omega⟩
    rw [hsplit, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      have hconst : ∑ T ∈ A.powersetCard j, (-1 : ℝ) ^ T.card =
          ∑ _T ∈ A.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [(Finset.mem_powersetCard.mp hT).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    · intro i _ j _ hij
      show Disjoint (A.powersetCard i) (A.powersetCard j)
      rw [Finset.disjoint_left]
      intro T hTi hTj
      have hi := (Finset.mem_powersetCard.mp hTi).2
      have hj := (Finset.mem_powersetCard.mp hTj).2
      exact hij (hi.symm.trans hj)
  rw [hgroup]
  by_cases hA : A = ∅
  · subst hA
    simp only [Finset.card_empty, ite_true]
    have h0 : ∑ j ∈ Finset.range (2 * r + 2), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    linarith
  · simp only [hA, ite_false]
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    rw [alternating_choose_sum hpos (2 * r + 1)]
    have hneg : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hneg]
    have hnn : (0 : ℝ) ≤ (Nat.choose (A.card - 1) (2 * r + 1) : ℝ) := Nat.cast_nonneg _
    linarith

@[category API, AMS 11]
private lemma bonferroni_lower_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset β) (P : Finset α) (bad : α → β → Prop) [∀ p m, Decidable (bad p m)] (r : ℕ) :
    ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        (-1 : ℝ) ^ T.card * ((U.filter (fun m => ∀ p ∈ T, bad p m)).card : ℝ) ≤
      ((U.filter (fun m => ∀ p ∈ P, ¬ bad p m)).card : ℝ) := by
  have hlhs :
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
          (-1 : ℝ) ^ T.card * ((U.filter (fun m => ∀ p ∈ T, bad p m)).card : ℝ) =
        ∑ m ∈ U, ∑ T ∈ (P.filter (fun p => bad p m)).powerset.filter (fun T => T.card ≤ 2 * r + 1),
          (-1 : ℝ) ^ T.card := by
    trans (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        ∑ m ∈ U, if ∀ p ∈ T, bad p m then (-1 : ℝ) ^ T.card else 0)
    · apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hTP, hcard⟩, hbad⟩
        exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hTP hp, hbad p hp⟩, hcard⟩
      · rintro ⟨hTsub, hcard⟩
        exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hTsub hp)).1, hcard⟩,
          fun p hp => (Finset.mem_filter.mp (hTsub hp)).2⟩
  rw [hlhs]
  have hrhs : ((U.filter (fun m => ∀ p ∈ P, ¬ bad p m)).card : ℝ) =
      ∑ m ∈ U, if P.filter (fun p => bad p m) = ∅ then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext m
    simp [Finset.filter_eq_empty_iff]
  rw [hrhs]
  apply Finset.sum_le_sum
  intro m _
  exact bonferroni_pointwise (P.filter (fun p => bad p m)) r

@[category API, AMS 11]
private lemma prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) :
    ∏ p ∈ P, (1 - f p) = ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
  have h1 : ∏ p ∈ P, (1 - f p) = ∏ p ∈ P, (1 + (-f p)) := by
    apply Finset.prod_congr rfl
    intro p _
    ring
  rw [h1, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_neg]

@[category API, AMS 11]
private lemma tail_powerset_bound {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (L : ℕ) :
    ∑ T ∈ P.powerset.filter (fun T => L ≤ T.card), ∏ p ∈ T, f p ≤
      Real.exp (Real.exp 1 * (∑ p ∈ P, f p) - (L : ℝ)) := by
  have hstep1 :
      ∑ T ∈ P.powerset.filter (fun T => L ≤ T.card), ∏ p ∈ T, f p ≤
        ∑ T ∈ P.powerset.filter (fun T => L ≤ T.card),
          Real.exp (-(L : ℝ)) * ((Real.exp 1) ^ T.card * ∏ p ∈ T, f p) := by
    apply Finset.sum_le_sum
    intro T hT
    have hTsub : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hL : L ≤ T.card := (Finset.mem_filter.mp hT).2
    have hprod_nn : 0 ≤ ∏ p ∈ T, f p := Finset.prod_nonneg (fun p hp => hf p (hTsub hp))
    have h1 : 1 ≤ Real.exp (-(L : ℝ)) * (Real.exp 1) ^ T.card := by
      rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
      exact Real.one_le_exp (by have : (L : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hL; linarith)
    calc ∏ p ∈ T, f p = 1 * ∏ p ∈ T, f p := (one_mul _).symm
      _ ≤ (Real.exp (-(L : ℝ)) * (Real.exp 1) ^ T.card) * ∏ p ∈ T, f p :=
          mul_le_mul_of_nonneg_right h1 hprod_nn
      _ = Real.exp (-(L : ℝ)) * ((Real.exp 1) ^ T.card * ∏ p ∈ T, f p) := by ring
  have hstep2 :
      ∑ T ∈ P.powerset.filter (fun T => L ≤ T.card),
          Real.exp (-(L : ℝ)) * ((Real.exp 1) ^ T.card * ∏ p ∈ T, f p) ≤
        ∑ T ∈ P.powerset, Real.exp (-(L : ℝ)) * ((Real.exp 1) ^ T.card * ∏ p ∈ T, f p) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro T hT _
    have hTsub : T ⊆ P := Finset.mem_powerset.mp hT
    have hprod_nn : 0 ≤ ∏ p ∈ T, f p := Finset.prod_nonneg (fun p hp => hf p (hTsub hp))
    positivity
  have hstep3 :
      ∑ T ∈ P.powerset, Real.exp (-(L : ℝ)) * ((Real.exp 1) ^ T.card * ∏ p ∈ T, f p) =
        Real.exp (-(L : ℝ)) * ∏ p ∈ P, (1 + Real.exp 1 * f p) := by
    rw [← Finset.mul_sum, Finset.prod_one_add]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hstep4 :
      ∏ p ∈ P, (1 + Real.exp 1 * f p) ≤ Real.exp (Real.exp 1 * ∑ p ∈ P, f p) := by
    calc ∏ p ∈ P, (1 + Real.exp 1 * f p)
        ≤ ∏ p ∈ P, Real.exp (Real.exp 1 * f p) := by
          apply Finset.prod_le_prod
          · intro p hp
            have := hf p hp
            positivity
          · intro p _
            linarith [Real.add_one_le_exp (Real.exp 1 * f p)]
      _ = Real.exp (∑ p ∈ P, Real.exp 1 * f p) := (Real.exp_sum P _).symm
      _ = Real.exp (Real.exp 1 * ∑ p ∈ P, f p) := by rw [← Finset.mul_sum]
  calc ∑ T ∈ P.powerset.filter (fun T => L ≤ T.card), ∏ p ∈ T, f p
      ≤ Real.exp (-(L : ℝ)) * ∏ p ∈ P, (1 + Real.exp 1 * f p) := by linarith
    _ ≤ Real.exp (-(L : ℝ)) * Real.exp (Real.exp 1 * ∑ p ∈ P, f p) :=
        mul_le_mul_of_nonneg_left hstep4 (Real.exp_pos _).le
    _ = Real.exp (Real.exp 1 * (∑ p ∈ P, f p) - (L : ℝ)) := by
        rw [← Real.exp_add]; ring_nf

@[category API, AMS 11]
private lemma sum_powersetCard_prod_le {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∀ j : ℕ, ∑ T ∈ P.powersetCard j, ∏ p ∈ T, w p ≤ (∑ p ∈ P, w p) ^ j := by
  induction P using Finset.induction_on with
  | empty =>
    intro j
    rcases j with _ | j
    · simp
    · have hempty : Finset.powersetCard (j + 1) (∅ : Finset α) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [hempty]
  | @insert a s ha ih =>
    intro j
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ p ∈ s, 0 ≤ w p := fun p hp => hw p (Finset.mem_insert_of_mem hp)
    have hW_nn : 0 ≤ ∑ p ∈ s, w p := Finset.sum_nonneg hws
    rcases j with _ | j
    · simp
    · rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · have h1 : ∑ T ∈ s.powersetCard (j + 1), ∏ p ∈ T, w p ≤ (∑ p ∈ s, w p) ^ (j + 1) :=
            ih hws (j + 1)
          have h2 : ∑ T ∈ s.powersetCard j, ∏ p ∈ insert a T, w p =
              w a * ∑ T ∈ s.powersetCard j, ∏ p ∈ T, w p := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro T hT
            have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
            rw [Finset.prod_insert haT]
          have h3 : w a * ∑ T ∈ s.powersetCard j, ∏ p ∈ T, w p ≤ w a * (∑ p ∈ s, w p) ^ j :=
            mul_le_mul_of_nonneg_left (ih hws j) hwa
          rw [h2, Finset.sum_insert ha]
          have h4 : (∑ p ∈ s, w p) ^ j ≤ (w a + ∑ p ∈ s, w p) ^ j :=
            pow_le_pow_left₀ hW_nn (by linarith) j
          calc ∑ T ∈ s.powersetCard (j + 1), ∏ p ∈ T, w p +
                w a * ∑ T ∈ s.powersetCard j, ∏ p ∈ T, w p
              ≤ (∑ p ∈ s, w p) ^ (j + 1) + w a * (∑ p ∈ s, w p) ^ j := add_le_add h1 h3
            _ = (∑ p ∈ s, w p) ^ j * (w a + ∑ p ∈ s, w p) := by ring
            _ ≤ (w a + ∑ p ∈ s, w p) ^ j * (w a + ∑ p ∈ s, w p) :=
                mul_le_mul_of_nonneg_right h4 (by linarith)
            _ = (w a + ∑ p ∈ s, w p) ^ (j + 1) := by ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
          have ha2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
          have := congrArg (fun S => S.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_image] at hT2
        rcases hT2 with ⟨T', _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a T'))

@[category API, AMS 11]
private lemma small_powerset_prod_le {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (L : ℕ) :
    ∑ T ∈ P.powerset.filter (fun T => T.card ≤ L), ∏ p ∈ T, w p ≤
      (1 + ∑ p ∈ P, w p) ^ L := by
  have hsplit : P.powerset.filter (fun T => T.card ≤ L) =
      (Finset.range (L + 1)).biUnion (fun j => P.powersetCard j) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · intro ⟨hsub, hcard⟩
      exact ⟨T.card, by omega, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, rfl⟩
      exact ⟨hsub, by omega⟩
  rw [hsplit, Finset.sum_biUnion]
  · set W : ℝ := ∑ p ∈ P, w p
    have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
    calc ∑ j ∈ Finset.range (L + 1), ∑ T ∈ P.powersetCard j, ∏ p ∈ T, w p
        ≤ ∑ j ∈ Finset.range (L + 1), W ^ j :=
          Finset.sum_le_sum (fun j _ => sum_powersetCard_prod_le P w hw j)
      _ ≤ ∑ j ∈ Finset.range (L + 1), W ^ j * (1 : ℝ) ^ (L - j) * (Nat.choose L j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          have hch : (1 : ℝ) ≤ (Nat.choose L j : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : j ≤ L)
          simp only [one_pow, mul_one]
          exact le_mul_of_one_le_right (pow_nonneg hW_nn j) hch
      _ = (W + 1) ^ L := (add_pow W 1 L).symm
      _ = (1 + W) ^ L := by ring
  · intro i _ j _ hij
    show Disjoint (P.powersetCard i) (P.powersetCard j)
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

/- Section 3: CRT Counting on Intervals -/

@[category API, AMS 11]
private lemma zmod_cast_inj_on_Ico {q a s : ℕ} (hs : s ≤ q) :
    Set.InjOn (fun m : ℕ => (m : ZMod q)) (Finset.Ico a (a + s) : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
  rcases le_total m₁ m₂ with hle | hle
  · have hdvd : q ∣ m₂ - m₁ := by
      have h0 : ((m₂ - m₁ : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hle, heq, sub_self]
      exact (ZMod.natCast_eq_zero_iff (m₂ - m₁) q).mp h0
    have hlt : m₂ - m₁ < q := by omega
    have hzero : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd : q ∣ m₁ - m₂ := by
      have h0 : ((m₁ - m₂ : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hle, heq, sub_self]
      exact (ZMod.natCast_eq_zero_iff (m₁ - m₂) q).mp h0
    have hlt : m₁ - m₂ < q := by omega
    have hzero : m₁ - m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

@[category API, AMS 11]
private lemma card_filter_zmod_block {q : ℕ} (hq : 1 ≤ q) (b : ℕ) (r : ZMod q) :
    ((Finset.Ico b (b + q)).filter (fun m : ℕ => (m : ZMod q) = r)).card = 1 := by
  have : NeZero q := ⟨by omega⟩
  have hinj : Set.InjOn (fun m : ℕ => (m : ZMod q)) (Finset.Ico b (b + q) : Set ℕ) :=
    zmod_cast_inj_on_Ico le_rfl
  have himg_card : ((Finset.Ico b (b + q)).image (fun m : ℕ => (m : ZMod q))).card = q := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  have himg_univ : (Finset.Ico b (b + q)).image (fun m : ℕ => (m : ZMod q)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himg_card, ZMod.card]
  have hr_mem : r ∈ (Finset.Ico b (b + q)).image (fun m : ℕ => (m : ZMod q)) := by
    rw [himg_univ]; exact Finset.mem_univ r
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.mem_image.mp hr_mem
  have hfilter_eq : (Finset.Ico b (b + q)).filter (fun m : ℕ => (m : ZMod q) = r) = {m₀} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hmeq⟩
      exact hinj hm hm₀_mem (hmeq.trans hm₀_eq.symm)
    · rintro rfl
      exact ⟨hm₀_mem, hm₀_eq⟩
  rw [hfilter_eq, Finset.card_singleton]

@[category API, AMS 11]
private lemma card_filter_zmod_multi_block {q : ℕ} (hq : 1 ≤ q) (a t : ℕ) (r : ZMod q) :
    ((Finset.Ico a (a + q * t)).filter (fun m : ℕ => (m : ZMod q) = r)).card = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Ico a (a + q * (t + 1)) =
        Finset.Ico a (a + q * t) ∪ Finset.Ico (a + q * t) (a + q * t + q) := by
      have : a + q * (t + 1) = a + q * t + q := by ring
      rw [this, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [ih, card_filter_zmod_block hq (a + q * t) r]
    · refine Finset.disjoint_filter_filter ?_
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_Ico] at hm1 hm2
      omega

@[category API, AMS 11]
private lemma card_filter_zmod_Ico_approx {q : ℕ} (hq : 1 ≤ q) (a M : ℕ) (r : ZMod q) :
    |(((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod q) = r)).card : ℝ) -
        (M : ℝ) / q| ≤ 1 := by
  set t := M / q
  set s := M % q
  have hM : M = q * t + s := (Nat.div_add_mod M q).symm
  have hs : s < q := Nat.mod_lt M (by omega)
  have hsplit : Finset.Ico a (a + M) =
      Finset.Ico a (a + q * t) ∪ Finset.Ico (a + q * t) (a + q * t + s) := by
    have : a + M = a + q * t + s := by omega
    rw [this, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hdisj :
      Disjoint ((Finset.Ico a (a + q * t)).filter (fun m : ℕ => (m : ZMod q) = r))
        ((Finset.Ico (a + q * t) (a + q * t + s)).filter (fun m : ℕ => (m : ZMod q) = r)) := by
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_Ico] at hm1 hm2
    omega
  have hrem_le :
      ((Finset.Ico (a + q * t) (a + q * t + s)).filter (fun m : ℕ => (m : ZMod q) = r)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro m₁ hm₁ m₂ hm₂
    rw [Finset.mem_filter] at hm₁ hm₂
    exact zmod_cast_inj_on_Ico (le_of_lt hs) hm₁.1 hm₂.1 (hm₁.2.trans hm₂.2.symm)
  have hcard :
      ((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod q) = r)).card =
        t + ((Finset.Ico (a + q * t) (a + q * t + s)).filter
          (fun m : ℕ => (m : ZMod q) = r)).card := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
      card_filter_zmod_multi_block hq a t r]
  have hc_ge :
      (t : ℝ) ≤ (((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod q) = r)).card : ℝ) := by
    rw [hcard]; push_cast; linarith
  have hc_le :
      (((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod q) = r)).card : ℝ) ≤ (t : ℝ) + 1 := by
    rw [hcard]; push_cast
    have : (((Finset.Ico (a + q * t) (a + q * t + s)).filter
        (fun m : ℕ => (m : ZMod q) = r)).card : ℝ) ≤ 1 := by
      exact_mod_cast hrem_le
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hdiv_ge : (t : ℝ) ≤ (M : ℝ) / q := by
    rw [le_div_iff₀ hq_pos]
    have : (q * t : ℕ) ≤ M := by omega
    have : ((q * t : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr this
    push_cast at this; linarith
  have hdiv_le : (M : ℝ) / q ≤ (t : ℝ) + 1 := by
    rw [div_le_iff₀ hq_pos]
    have : M ≤ q * (t + 1) := by nlinarith
    have : (M : ℝ) ≤ ((q * (t + 1) : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast at this; linarith
  rw [abs_le]
  constructor <;> linarith

@[category API, AMS 11]
private lemma crt_residue_set (B : ∀ p : ℕ, Finset (ZMod p)) :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∃ S : Finset (ZMod (∏ p ∈ T, p)),
        S.card = ∏ p ∈ T, (B p).card ∧
        ∀ m : ℕ, (m : ZMod (∏ p ∈ T, p)) ∈ S ↔ ∀ p ∈ T, (m : ZMod p) ∈ B p := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty]
    refine ⟨Finset.univ, ?_, ?_⟩
    · simp
    · intro m
      exact ⟨fun _ _ hp => absurd hp (Finset.notMem_empty _), fun _ => Finset.mem_univ _⟩
  | @insert p s hp ih =>
    intro hprime
    have hp_prime : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    obtain ⟨S_s, hS_card, hS_mem⟩ := ih hs_prime
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    let e := ZMod.chineseRemainder hcop
    let S_ins : Finset (ZMod (p * ∏ q ∈ s, q)) :=
      ((B p) ×ˢ S_s).map e.symm.toEquiv.toEmbedding
    have hprod_eq : ∏ q ∈ insert p s, q = p * ∏ q ∈ s, q := Finset.prod_insert hp
    rw [hprod_eq]
    refine ⟨S_ins, ?_, ?_⟩
    · rw [Finset.card_map, Finset.card_product, hS_card, Finset.prod_insert hp]
    · intro m
      have hcast : e (m : ZMod (p * ∏ q ∈ s, q)) = ((m : ZMod p), (m : ZMod (∏ q ∈ s, q))) := by
        rw [map_natCast]
        rfl
      simp only [S_ins, Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
        have heq : e (m : ZMod (p * ∏ q ∈ s, q)) = (x, y) := by
          rw [← hxy]; exact e.apply_symm_apply (x, y)
        rw [hcast, Prod.mk.injEq] at heq
        intro q hq
        rw [Finset.mem_insert] at hq
        rcases hq with rfl | hqs
        · exact heq.1 ▸ hx
        · exact (hS_mem m).mp (heq.2 ▸ hy) q hqs
      · intro hall
        refine ⟨((m : ZMod p), (m : ZMod (∏ q ∈ s, q))),
          ⟨hall p (Finset.mem_insert_self p s),
            (hS_mem m).mpr (fun q hq => hall q (Finset.mem_insert_of_mem hq))⟩, ?_⟩
        rw [← hcast]
        exact e.symm_apply_apply _

@[category API, AMS 11]
private lemma crt_interval_count_approx (B : ∀ p : ℕ, Finset (ZMod p))
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (a M : ℕ) :
    |(((Finset.Ico a (a + M)).filter (fun m : ℕ => ∀ p ∈ T, (m : ZMod p) ∈ B p)).card : ℝ) -
        (M : ℝ) * ∏ p ∈ T, ((B p).card : ℝ) / (p : ℝ)| ≤
      ∏ p ∈ T, ((B p).card : ℝ) := by
  set Q : ℕ := ∏ p ∈ T, p
  obtain ⟨S, hS_card, hS_mem⟩ := crt_residue_set B T hT
  have hQ_pos : 1 ≤ Q := by
    have : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hT p hp).pos)
    omega
  have hfilter_eq :
      (Finset.Ico a (a + M)).filter (fun m : ℕ => ∀ p ∈ T, (m : ZMod p) ∈ B p) =
        (Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) ∈ S) := by
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => (hS_mem m).symm)
  rw [hfilter_eq]
  have hcard_sum :
      (((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) ∈ S)).card : ℝ) =
        ∑ r ∈ S, (((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) = r)).card : ℝ) := by
    have hnat : ((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) ∈ S)).card =
        ∑ r ∈ S, ((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) = r)).card := by
      have hbi : (Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) ∈ S) =
          S.biUnion (fun r => (Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) = r)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hm, hr⟩
          exact ⟨(m : ZMod Q), hr, hm, rfl⟩
        · rintro ⟨r, hr, hm, rfl⟩
          exact ⟨hm, hr⟩
      rw [hbi, Finset.card_biUnion]
      intro r₁ _ r₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      exact hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)
    rw [hnat, Nat.cast_sum]
  have hprod_div : (M : ℝ) * ∏ p ∈ T, ((B p).card : ℝ) / (p : ℝ) =
      ∑ _r ∈ S, (M : ℝ) / (Q : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.sum_const, nsmul_eq_mul]
    have hQ_cast : (Q : ℝ) = ∏ p ∈ T, (p : ℝ) := by
      simp [Q, Nat.cast_prod]
    have hS_cast : (S.card : ℝ) = ∏ p ∈ T, ((B p).card : ℝ) := by
      rw [hS_card, Nat.cast_prod]
    rw [hQ_cast, hS_cast]
    ring
  rw [hcard_sum, hprod_div, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ S, ((((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) = r)).card : ℝ) -
          (M : ℝ) / (Q : ℝ))|
      ≤ ∑ r ∈ S, |(((Finset.Ico a (a + M)).filter (fun m : ℕ => (m : ZMod Q) = r)).card : ℝ) -
          (M : ℝ) / (Q : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, (1 : ℝ) :=
        Finset.sum_le_sum (fun r _ => card_filter_zmod_Ico_approx hQ_pos a M r)
    _ = (S.card : ℝ) := by simp
    _ = ∏ p ∈ T, ((B p).card : ℝ) := by rw [hS_card, Nat.cast_prod]

/- Section 4: Number-Theoretic Structure of Prime Divisors of 2^n - 1 -/

@[category API, AMS 11]
private lemma prime_dvd_pow_sub_one_iff {p k n : ℕ} (hk : 1 ≤ k) :
    p ∣ k ^ n - 1 ↔ (k : ZMod p) ^ n = 1 := by
  have h1 : 1 ≤ k ^ n := Nat.one_le_pow n k hk
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero]

@[category API, AMS 11]
private lemma prime_dvd_two_pow_gcd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hdvd : p ∣ 2 ^ n - 1) : p ∣ 2 ^ (Nat.gcd n (p - 1)) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [prime_dvd_pow_sub_one_iff (by norm_num : 1 ≤ 2)] at hdvd ⊢
  simp only [Nat.cast_ofNat] at hdvd ⊢
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n ≠ 0)] at hdvd
    exact zero_ne_one hdvd
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hord1 : orderOf (2 : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one hdvd
  have hord2 : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hord : orderOf (2 : ZMod p) ∣ Nat.gcd n (p - 1) := Nat.dvd_gcd hord1 hord2
  exact orderOf_dvd_iff_pow_eq_one.mp hord

private noncomputable def badResidues (n P₀ p : ℕ) : Finset (ZMod p) :=
  if hp : p = 0 then ∅
  else
    letI : NeZero p := ⟨hp⟩
    Finset.univ.filter (fun x : ZMod p => (x * (P₀ : ZMod p)) ^ n = 1)

@[category API, AMS 11]
private lemma mem_badResidues_iff {n P₀ p : ℕ} (hp : p ≠ 0) (x : ZMod p) :
    x ∈ badResidues n P₀ p ↔ (x * (P₀ : ZMod p)) ^ n = 1 := by
  unfold badResidues
  rw [dif_neg hp]
  simp

@[category API, AMS 11]
private lemma badResidues_card_le_gcd {n P₀ p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hcop : Nat.Coprime p P₀) : (badResidues n P₀ p).card ≤ Nat.gcd n (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hP0_ne : (P₀ : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ P₀ := (ZMod.natCast_eq_zero_iff P₀ p).mp h0
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd dvd_rfl hdvd
      rwa [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one h1
  set d := Nat.gcd n (p - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (p - 1) (by omega)
  have hcard_eq : (badResidues n P₀ p).card =
      (Finset.univ.filter (fun y : ZMod p => y ^ n = 1)).card := by
    refine Finset.card_bij (fun x _ => x * (P₀ : ZMod p)) ?_ ?_ ?_
    · intro x hx
      rw [mem_badResidues_iff hp0] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro x₁ _ x₂ _ h
      exact mul_right_cancel₀ hP0_ne h
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨y * (P₀ : ZMod p)⁻¹, ?_, by simp [mul_assoc, inv_mul_cancel₀ hP0_ne]⟩
      rw [mem_badResidues_iff hp0, mul_assoc, inv_mul_cancel₀ hP0_ne, mul_one]
      exact hy.2
  rw [hcard_eq]
  have hsub : Finset.univ.filter (fun y : ZMod p => y ^ n = 1) ⊆
      (Polynomial.nthRoots d (1 : ZMod p)).toFinset := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hyn : y ^ n = 1 := hy.2
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : n ≠ 0)] at hyn
      exact zero_ne_one hyn
    have hfermat : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
    have hyd : y ^ d = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hyn)
        (orderOf_dvd_of_pow_eq_one hfermat))
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hd_pos]
    exact hyd
  calc (Finset.univ.filter (fun y : ZMod p => y ^ n = 1)).card
      ≤ (Polynomial.nthRoots d (1 : ZMod p)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (Polynomial.nthRoots d (1 : ZMod p)).card := Multiset.toFinset_card_le _
    _ ≤ d := Polynomial.card_nthRoots d (1 : ZMod p)

/- Section 5: Sieve Bounds and Existence of Small k -/

@[category API, AMS 11]
private lemma P0_le_pow_divisors {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ (2 ^ n - 1).primeFactors.filter (fun p => p - 1 ∣ n), p ≤
      (n + 1) ^ n.divisors.card := by
  set P₀_set := (2 ^ n - 1).primeFactors.filter (fun p => p - 1 ∣ n)
  have hcard : P₀_set.card ≤ n.divisors.card := by
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (P₀_set : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1).two_le
      have h2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₂).1).two_le
      omega
    calc P₀_set.card = (P₀_set.image (fun p => p - 1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ n.divisors.card := by
        apply Finset.card_le_card
        intro d hd
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2, by omega⟩
  calc ∏ p ∈ P₀_set, p
      ≤ ∏ _p ∈ P₀_set, (n + 1) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hle : p - 1 ≤ n := Nat.le_of_dvd (by omega) (Finset.mem_filter.mp hp).2
        omega
    _ = (n + 1) ^ P₀_set.card := Finset.prod_const _
    _ ≤ (n + 1) ^ n.divisors.card := Nat.pow_le_pow_right (by omega) hcard

@[category API, AMS 11]
private lemma prod_primes_dvd_nat {S : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ m) : ∏ p ∈ S, p ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp_prime : p.Prime := hp p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun h => hps (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self p s))
      (ih hs_prime (fun q hq => hd q (Finset.mem_insert_of_mem hq)))

@[category API, AMS 11]
private lemma sum_gcd_div_prime_le {n : ℕ} (hn : 1 ≤ n) (P_set : Finset ℕ)
    (hprime : ∀ p ∈ P_set, p.Prime) (hdvd : ∀ p ∈ P_set, p ∣ 2 ^ n - 1) :
    ∑ p ∈ P_set, (Nat.gcd n (p - 1) : ℝ) / (p : ℝ) ≤
      (n.divisors.card : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hpart : ∑ p ∈ P_set, (Nat.gcd n (p - 1) : ℝ) / (p : ℝ) =
      ∑ d ∈ n.divisors,
        ∑ p ∈ P_set.filter (fun p => Nat.gcd n (p - 1) = d), (d : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.gcd n (p - 1)) (t := n.divisors)]
    · apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    · intro p _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n (p - 1), by omega⟩
  rw [hpart]
  calc ∑ d ∈ n.divisors,
          ∑ p ∈ P_set.filter (fun p => Nat.gcd n (p - 1) = d), (d : ℝ) / (p : ℝ)
      ≤ ∑ _d ∈ n.divisors, (1 + Real.log (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        set Pd := P_set.filter (fun p => Nat.gcd n (p - 1) = d)
        have hd_dvd_n : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_n (by omega)
        have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd_n
        have hPd_card : Pd.card ≤ d := by
          have hprod_dvd : ∏ p ∈ Pd, p ∣ 2 ^ d - 1 := by
            refine prod_primes_dvd_nat
              (fun p hp => hprime p (Finset.mem_filter.mp hp).1) ?_
            intro p hp
            have hp_set := (Finset.mem_filter.mp hp).1
            have hgcd := (Finset.mem_filter.mp hp).2
            rw [← hgcd]
            exact prime_dvd_two_pow_gcd (hprime p hp_set) hn (hdvd p hp_set)
          have h2d_pos : 0 < 2 ^ d - 1 := by
            have : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd_pos
            omega
          have h2pow : 2 ^ Pd.card ≤ ∏ p ∈ Pd, p := by
            calc 2 ^ Pd.card = ∏ _p ∈ Pd, 2 := (Finset.prod_const 2).symm
              _ ≤ ∏ p ∈ Pd, p := Finset.prod_le_prod'
                  (fun p hp => (hprime p (Finset.mem_filter.mp hp).1).two_le)
          have hlt : 2 ^ Pd.card < 2 ^ d := by
            have hle : ∏ p ∈ Pd, p ≤ 2 ^ d - 1 := Nat.le_of_dvd h2d_pos hprod_dvd
            omega
          exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt)
        let f : ℕ → ℕ := fun p => (p - 1) / d
        have hf_mul : ∀ p ∈ Pd, f p * d + 1 = p := by
          intro p hp
          have hp2 := (hprime p (Finset.mem_filter.mp hp).1).two_le
          have hgcd : Nat.gcd n (p - 1) = d := (Finset.mem_filter.mp hp).2
          have hd_dvd : d ∣ p - 1 := hgcd ▸ Nat.gcd_dvd_right n (p - 1)
          have hdiv : f p * d = p - 1 := Nat.div_mul_cancel hd_dvd
          omega
        have hf_pos : ∀ p ∈ Pd, 1 ≤ f p := by
          intro p hp
          have hp2 := (hprime p (Finset.mem_filter.mp hp).1).two_le
          have hmul := hf_mul p hp
          by_contra h0
          have : f p = 0 := by omega
          rw [this, zero_mul] at hmul
          omega
        have hf_inj : Set.InjOn f (Pd : Set ℕ) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := hf_mul p₁ hp₁
          have h2 := hf_mul p₂ hp₂
          rw [heq] at h1
          omega
        set J := Pd.image f
        have hJ_pos : ∀ j ∈ J, 1 ≤ j := by
          intro j hj
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
          exact hf_pos p hp
        have hJ_card : J.card ≤ n := by
          rw [Finset.card_image_of_injOn hf_inj]
          omega
        have hsum_dp : ∑ p ∈ Pd, (d : ℝ) / (p : ℝ) ≤ ∑ j ∈ J, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.sum_image hf_inj]
          apply Finset.sum_le_sum
          intro p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) :=
            Nat.cast_pos.mpr (hprime p (Finset.mem_filter.mp hp).1).pos
          have hfp_pos : (0 : ℝ) < (f p : ℝ) := Nat.cast_pos.mpr (hf_pos p hp)
          rw [div_le_div_iff₀ hp_pos hfp_pos, one_mul]
          have hmul := hf_mul p hp
          have : (d * f p : ℕ) ≤ p := by nlinarith
          have : ((d * f p : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr this
          push_cast at this
          linarith
        rcases Nat.eq_zero_or_pos J.card with hJ0 | hJpos
        · have hJempty : J = ∅ := Finset.card_eq_zero.mp hJ0
          rw [hJempty, Finset.sum_empty] at hsum_dp
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
          linarith
        · calc ∑ p ∈ Pd, (d : ℝ) / (p : ℝ)
              ≤ ∑ j ∈ J, (1 : ℝ) / (j : ℝ) := hsum_dp
            _ ≤ ∑ i ∈ Finset.Icc 1 J.card, (1 : ℝ) / (i : ℝ) := sum_inv_le_harmonic J hJ_pos
            _ ≤ 1 + Real.log (J.card : ℝ) := harmonic_le_one_add_log J.card hJpos
            _ ≤ 1 + Real.log (n : ℝ) := by
                have hlog_le : Real.log (J.card : ℝ) ≤ Real.log (n : ℝ) :=
                  Real.log_le_log (Nat.cast_pos.mpr hJpos) (Nat.cast_le.mpr hJ_card)
                linarith
    _ = (n.divisors.card : ℝ) * (1 + Real.log (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

@[category API, AMS 11]
private lemma sieve_survivor_exists (P_set : Finset ℕ) (B : ∀ p : ℕ, Finset (ZMod p))
    (hprime : ∀ p ∈ P_set, p.Prime)
    (hα_half : ∀ p ∈ P_set, ((B p).card : ℝ) / (p : ℝ) ≤ 1 / 2)
    {S W_ub : ℝ} {r M : ℕ}
    (hS : S = ∑ p ∈ P_set, ((B p).card : ℝ) / (p : ℝ))
    (hW_ub : ∑ p ∈ P_set, ((B p).card : ℝ) ≤ W_ub)
    (hr_ge : 3 * S ≤ (r : ℝ))
    (hM_gt : 2 * Real.exp (2 * S) * (1 + W_ub) ^ (2 * r + 1) < (M : ℝ)) :
    ∃ m ∈ Finset.Ico 2 (2 + M), ∀ p ∈ P_set, (m : ZMod p) ∉ B p := by
  let α : ℕ → ℝ := fun p => ((B p).card : ℝ) / (p : ℝ)
  have hα_nn : ∀ p ∈ P_set, 0 ≤ α p := fun p _ => by positivity
  have hS_nn : 0 ≤ S := hS ▸ Finset.sum_nonneg hα_nn
  have hmain_term :
      (1 / 2 : ℝ) * Real.exp (-2 * S) ≤
        ∑ T ∈ P_set.powerset.filter (fun T => T.card ≤ 2 * r + 1),
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, α p := by
    have hfull :
        ∏ p ∈ P_set, (1 - α p) =
          (∑ T ∈ P_set.powerset.filter (fun T => T.card ≤ 2 * r + 1),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, α p) +
            (∑ T ∈ P_set.powerset.filter (fun T => ¬ T.card ≤ 2 * r + 1),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, α p) := by
      rw [prod_one_sub_eq_sum_powerset, Finset.sum_filter_add_sum_filter_not]
    have hprod_lb : Real.exp (-2 * S) ≤ ∏ p ∈ P_set, (1 - α p) := by
      calc Real.exp (-2 * S) = Real.exp (∑ p ∈ P_set, (-2 * α p)) := by
            rw [← Finset.mul_sum, ← hS]
        _ = ∏ p ∈ P_set, Real.exp (-2 * α p) := Real.exp_sum P_set _
        _ ≤ ∏ p ∈ P_set, (1 - α p) := by
            apply Finset.prod_le_prod
            · intro p _; exact (Real.exp_pos _).le
            · intro p hp; exact one_sub_ge_exp_neg_two (hα_nn p hp) (hα_half p hp)
    have htail_le :
        ∑ T ∈ P_set.powerset.filter (fun T => ¬ T.card ≤ 2 * r + 1),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, α p ≤
          (1 / 2 : ℝ) * Real.exp (-2 * S) := by
      have hfilter_eq : P_set.powerset.filter (fun T => ¬ T.card ≤ 2 * r + 1) =
          P_set.powerset.filter (fun T => 2 * r + 2 ≤ T.card) := by
        ext T
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hfilter_eq]
      have h1 :
          ∑ T ∈ P_set.powerset.filter (fun T => 2 * r + 2 ≤ T.card),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, α p ≤
            ∑ T ∈ P_set.powerset.filter (fun T => 2 * r + 2 ≤ T.card), ∏ p ∈ T, α p := by
        apply Finset.sum_le_sum
        intro T hT
        have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hprod_nn : 0 ≤ ∏ p ∈ T, α p := Finset.prod_nonneg (fun p hp => hα_nn p (hTsub hp))
        have hsign : (-1 : ℝ) ^ T.card ≤ 1 := by
          rcases Nat.even_or_odd T.card with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk, ← two_mul, pow_mul]; norm_num
          · rw [hk, pow_succ, pow_mul]; norm_num
        nlinarith
      have h2 : ∑ T ∈ P_set.powerset.filter (fun T => 2 * r + 2 ≤ T.card), ∏ p ∈ T, α p ≤
          Real.exp (Real.exp 1 * S - ((2 * r + 2 : ℕ) : ℝ)) := by
        rw [hS]
        exact tail_powerset_bound P_set α hα_nn (2 * r + 2)
      have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_le : Real.exp 1 * S - ((2 * r + 2 : ℕ) : ℝ) ≤ -2 * S - 1 := by
        push_cast
        nlinarith
      have h3 : Real.exp (Real.exp 1 * S - ((2 * r + 2 : ℕ) : ℝ)) ≤ Real.exp (-2 * S - 1) :=
        Real.exp_le_exp.mpr hexp_le
      have h4 : Real.exp (-2 * S - 1) ≤ (1 / 2 : ℝ) * Real.exp (-2 * S) := by
        rw [show (-2 * S - 1 : ℝ) = -1 + (-2 * S) by ring, Real.exp_add, Real.exp_neg]
        have hinv : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) he_ge2
        exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      linarith
    linarith
  set U : Finset ℕ := Finset.Ico 2 (2 + M)
  have hsurv_pos :
      0 < ((U.filter (fun m : ℕ => ∀ p ∈ P_set, ¬ ((m : ZMod p) ∈ B p))).card : ℝ) := by
    have hbonf := bonferroni_lower_bound U P_set (fun p m => (m : ZMod p) ∈ B p) r
    have hterm_lb :
        (M : ℝ) * (∑ T ∈ P_set.powerset.filter (fun T => T.card ≤ 2 * r + 1),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, α p) -
          (∑ T ∈ P_set.powerset.filter (fun T => T.card ≤ 2 * r + 1),
            ∏ p ∈ T, ((B p).card : ℝ)) ≤
        ∑ T ∈ P_set.powerset.filter (fun T => T.card ≤ 2 * r + 1),
          (-1 : ℝ) ^ T.card * ((U.filter (fun m : ℕ => ∀ p ∈ T, (m : ZMod p) ∈ B p)).card : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro T hT
      have hTsub : T ⊆ P_set := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTprime : ∀ p ∈ T, p.Prime := fun p hp => hprime p (hTsub hp)
      have hcrt := crt_interval_count_approx B T hTprime 2 M
      have habs := abs_le.mp hcrt
      rcases Nat.even_or_odd T.card with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hsign : (-1 : ℝ) ^ T.card = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
        rw [hsign]
        change (M : ℝ) * (1 * ∏ p ∈ T, α p) - ∏ p ∈ T, ((B p).card : ℝ) ≤
          1 * ((U.filter (fun m : ℕ => ∀ p ∈ T, (m : ZMod p) ∈ B p)).card : ℝ)
        linarith
      · have hsign : (-1 : ℝ) ^ T.card = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
        rw [hsign]
        change (M : ℝ) * (-1 * ∏ p ∈ T, α p) - ∏ p ∈ T, ((B p).card : ℝ) ≤
          -1 * ((U.filter (fun m : ℕ => ∀ p ∈ T, (m : ZMod p) ∈ B p)).card : ℝ)
        linarith
    have hrem_ub :
        ∑ T ∈ P_set.powerset.filter (fun T => T.card ≤ 2 * r + 1),
            ∏ p ∈ T, ((B p).card : ℝ) ≤ (1 + W_ub) ^ (2 * r + 1) := by
      have hsum_nn : 0 ≤ 1 + ∑ p ∈ P_set, ((B p).card : ℝ) :=
        add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      calc ∑ T ∈ P_set.powerset.filter (fun T => T.card ≤ 2 * r + 1),
              ∏ p ∈ T, ((B p).card : ℝ)
          ≤ (1 + ∑ p ∈ P_set, ((B p).card : ℝ)) ^ (2 * r + 1) :=
            small_powerset_prod_le P_set (fun p => ((B p).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) _
        _ ≤ (1 + W_ub) ^ (2 * r + 1) :=
            pow_le_pow_left₀ hsum_nn (add_le_add le_rfl hW_ub) _
    have hmain_pos :
        (1 + W_ub) ^ (2 * r + 1) < (M : ℝ) * ((1 / 2 : ℝ) * Real.exp (-2 * S)) := by
      have hmul := mul_lt_mul_of_pos_right hM_gt
        (show (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-2 * S) by positivity)
      have hcancel : Real.exp (2 * S) * Real.exp (-2 * S) = 1 := by
        rw [← Real.exp_add]; simp
      have hsimp : (2 * Real.exp (2 * S) * (1 + W_ub) ^ (2 * r + 1)) *
          ((1 / 2 : ℝ) * Real.exp (-2 * S)) = (1 + W_ub) ^ (2 * r + 1) := by
        calc (2 * Real.exp (2 * S) * (1 + W_ub) ^ (2 * r + 1)) *
              ((1 / 2 : ℝ) * Real.exp (-2 * S))
            = (Real.exp (2 * S) * Real.exp (-2 * S)) * (1 + W_ub) ^ (2 * r + 1) := by ring
          _ = (1 + W_ub) ^ (2 * r + 1) := by rw [hcancel, one_mul]
      linarith
    have hmain2 : (M : ℝ) * ((1 / 2 : ℝ) * Real.exp (-2 * S)) ≤
        (M : ℝ) * (∑ T ∈ P_set.powerset.filter (fun T => T.card ≤ 2 * r + 1),
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, α p) :=
      mul_le_mul_of_nonneg_left hmain_term (Nat.cast_nonneg M)
    linarith
  have hnonempty : (U.filter (fun m : ℕ => ∀ p ∈ P_set, ¬ ((m : ZMod p) ∈ B p))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hsurv_pos
    exact lt_irrefl 0 hsurv_pos
  obtain ⟨m, hm⟩ := hnonempty
  rw [Finset.mem_filter] at hm
  exact ⟨m, hm.1, hm.2⟩

@[category API, AMS 11]
private lemma K_le_exp_tau_log_sq {n : ℕ} (hn : 16 ≤ n) :
    (K n : ℝ) ≤ Real.exp (50 * (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have h2n_ne : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
    omega
  set P_all : Finset ℕ := (2 ^ n - 1).primeFactors
  set P₀_set : Finset ℕ := P_all.filter (fun p => p - 1 ∣ n)
  set P_set : Finset ℕ := P_all.filter (fun p => ¬ (p - 1 ∣ n))
  set P₀ : ℕ := ∏ p ∈ P₀_set, p
  have hP_all_prime : ∀ p ∈ P_all, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hP_all_dvd : ∀ p ∈ P_all, p ∣ 2 ^ n - 1 := fun p hp => Nat.dvd_of_mem_primeFactors hp
  have hP_set_prime : ∀ p ∈ P_set, p.Prime := fun p hp => hP_all_prime p (Finset.mem_filter.mp hp).1
  have hP_set_dvd : ∀ p ∈ P_set, p ∣ 2 ^ n - 1 := fun p hp => hP_all_dvd p (Finset.mem_filter.mp hp).1
  have hP₀_pos : 1 ≤ P₀ := by
    have : 0 < ∏ p ∈ P₀_set, p :=
      Finset.prod_pos (fun p hp => (hP_all_prime p (Finset.mem_filter.mp hp).1).pos)
    omega
  have hP₀_le : P₀ ≤ (n + 1) ^ n.divisors.card := P0_le_pow_divisors hn1
  have hP_cop : ∀ p ∈ P_set, Nat.Coprime p P₀ := by
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hne : p ≠ q := by
      intro heq
      subst heq
      exact (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    exact (Nat.coprime_primes (hP_set_prime p hp)
      (hP_all_prime q (Finset.mem_filter.mp hq).1)).mpr hne
  let B' : ∀ p : ℕ, Finset (ZMod p) := badResidues n P₀
  have hB'_le_gcd : ∀ p ∈ P_set, (B' p).card ≤ Nat.gcd n (p - 1) := fun p hp =>
    badResidues_card_le_gcd (hP_set_prime p hp) hn1 (hP_cop p hp)
  have hα_half : ∀ p ∈ P_set, ((B' p).card : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    intro p hp
    have hp_prime := hP_set_prime p hp
    have hnot : ¬ (p - 1 ∣ n) := (Finset.mem_filter.mp hp).2
    set d := Nat.gcd n (p - 1)
    have hd_ne : d ≠ p - 1 := fun heq => hnot (heq ▸ Nat.gcd_dvd_left n (p - 1))
    obtain ⟨j, hj⟩ := Nat.gcd_dvd_right n (p - 1)
    have hj_ge2 : 2 ≤ j := by
      have hp2 := hp_prime.two_le
      rcases j with _ | _ | j
      · omega
      · simp at hj; exact absurd hj.symm hd_ne
      · omega
    have hj' : p - 1 = d * j := hj
    have h2d : 2 * d ≤ p :=
      calc 2 * d = d * 2 := mul_comm 2 d
        _ ≤ d * j := Nat.mul_le_mul_left d hj_ge2
        _ = p - 1 := hj'.symm
        _ ≤ p := Nat.sub_le p 1
    have hcard : (B' p).card ≤ d := hB'_le_gcd p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    rw [div_le_div_iff₀ hp_pos (by norm_num)]
    have : ((2 * (B' p).card : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at this
    linarith
  have hP_set_card : P_set.card ≤ n := by
    have hprod_dvd : ∏ p ∈ P_set, p ∣ 2 ^ n - 1 :=
      prod_primes_dvd_nat hP_set_prime hP_set_dvd
    have h2pow : 2 ^ P_set.card ≤ ∏ p ∈ P_set, p := by
      calc 2 ^ P_set.card = ∏ _p ∈ P_set, 2 := (Finset.prod_const 2).symm
        _ ≤ ∏ p ∈ P_set, p := Finset.prod_le_prod' (fun p hp => (hP_set_prime p hp).two_le)
    have hlt : 2 ^ P_set.card < 2 ^ n := by
      have hle : ∏ p ∈ P_set, p ≤ 2 ^ n - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h2n_ne) hprod_dvd
      omega
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt)
  have hW_le : ∑ p ∈ P_set, ((B' p).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc ∑ p ∈ P_set, ((B' p).card : ℝ)
        ≤ ∑ _p ∈ P_set, (n : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact_mod_cast le_trans (hB'_le_gcd p hp) (Nat.gcd_le_left (p - 1) (by omega))
      _ = (P_set.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP_set_card) (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 := by ring
  set S : ℝ := ∑ p ∈ P_set, ((B' p).card : ℝ) / (p : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS_le : S ≤ (n.divisors.card : ℝ) * (1 + Real.log (n : ℝ)) := by
    calc S ≤ ∑ p ∈ P_set, (Nat.gcd n (p - 1) : ℝ) / (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hB'_le_gcd p hp)) (Nat.cast_nonneg p)
      _ ≤ (n.divisors.card : ℝ) * (1 + Real.log (n : ℝ)) :=
          sum_gcd_div_prime_le hn1 P_set hP_set_prime hP_set_dvd
  set r : ℕ := Nat.ceil (3 * S)
  set M : ℕ := Nat.ceil (2 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1)) + 1
  have hr_ge : 3 * S ≤ (r : ℝ) := Nat.le_ceil (3 * S)
  have hM_gt : 2 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1) < (M : ℝ) := by
    have hceil := Nat.le_ceil (2 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1))
    have hcast :
        (M : ℝ) = (Nat.ceil (2 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1)) : ℝ) + 1 :=
      Nat.cast_add_one _
    linarith
  obtain ⟨m, hm_mem, hm_good⟩ :=
    sieve_survivor_exists P_set B' hP_set_prime hα_half rfl hW_le hr_ge hM_gt
  have hm_ge2 : 2 ≤ m := (Finset.mem_Ico.mp hm_mem).1
  have hm_lt : m < 2 + M := (Finset.mem_Ico.mp hm_mem).2
  set k : ℕ := m * P₀
  have hk_ge2 : 2 ≤ k := calc 2 = 2 * 1 := by norm_num
    _ ≤ m * P₀ := Nat.mul_le_mul hm_ge2 hP₀_pos
  have hk_cop : Nat.Coprime (k ^ n - 1) (2 ^ n - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_k : p ∣ k ^ n - 1 := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
    have hp_2 : p ∣ 2 ^ n - 1 := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
    have hp_all : p ∈ P_all := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_2, h2n_ne⟩
    by_cases hdiv : p - 1 ∣ n
    · have hp₀ : p ∈ P₀_set := Finset.mem_filter.mpr ⟨hp_all, hdiv⟩
      have hp_k' : p ∣ k := dvd_trans (Finset.dvd_prod_of_mem _ hp₀) (dvd_mul_left P₀ m)
      have hp_kn : p ∣ k ^ n := dvd_pow hp_k' (by omega : n ≠ 0)
      have h1_le : 1 ≤ k ^ n := Nat.one_le_pow n k (by omega)
      have hp_1 : p ∣ 1 := by
        rw [← Nat.sub_sub_self h1_le]
        exact Nat.dvd_sub hp_kn hp_k
      exact hp_prime.not_dvd_one hp_1
    · have hp_set : p ∈ P_set := Finset.mem_filter.mpr ⟨hp_all, hdiv⟩
      have hbad : (m : ZMod p) ∈ B' p := by
        rw [mem_badResidues_iff hp_prime.ne_zero, ← Nat.cast_mul,
          ← prime_dvd_pow_sub_one_iff (by omega : 1 ≤ m * P₀)]
        exact hp_k
      exact hm_good p hp_set hbad
  have hK_le : K n ≤ k := Nat.sInf_le ⟨hk_ge2, hk_cop⟩
  -- Explicit numeric bound: (2 + M) * P₀ ≤ exp (50 * τ(n) * (log n)^2)
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have he2 : Real.exp 2 ≤ 16 := by
      have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) (le_trans he2 h16)
    rwa [Real.log_exp] at this
  have htau_ge2 : (2 : ℝ) ≤ (n.divisors.card : ℝ) := by
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hcard2 : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    exact_mod_cast (hcard2 ▸ Finset.card_le_card hsub : 2 ≤ n.divisors.card)
  have hM2_le : ((2 + M : ℕ) : ℝ) ≤
      6 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1) := by
    have hceil_lt :
        (Nat.ceil (2 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1)) : ℝ) <
          2 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hbase_ge1 : (1 : ℝ) ≤ Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1) := by
      have h1 : (1 : ℝ) ≤ Real.exp (2 * S) := Real.one_le_exp (by linarith)
      have h2 : (1 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ (2 * r + 1) := one_le_pow₀ (by nlinarith)
      nlinarith
    have hMcast : ((2 + M : ℕ) : ℝ) =
        (Nat.ceil (2 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1)) : ℝ) + 3 := by
      simp only [M]; push_cast; ring
    linarith
  have h1n2_le : 1 + (n : ℝ) ^ 2 ≤ Real.exp (3 * Real.log (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hcube : 1 + (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have hexp : (n : ℝ) ^ 3 = Real.exp (3 * Real.log (n : ℝ)) := by
      rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    linarith
  have hP₀_exp : (P₀ : ℝ) ≤ Real.exp (2 * (n.divisors.card : ℝ) * Real.log (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by push_cast; nlinarith
    calc (P₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ n.divisors.card := by exact_mod_cast hP₀_le
      _ ≤ ((n : ℝ) ^ 2) ^ n.divisors.card := pow_le_pow_left₀ (by positivity) hsq _
      _ = (n : ℝ) ^ (2 * n.divisors.card) := by rw [← pow_mul]
      _ = Real.exp (((2 * n.divisors.card : ℕ) : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      _ = Real.exp (2 * (n.divisors.card : ℝ) * Real.log (n : ℝ)) := by push_cast; ring_nf
  have hr_le : ((2 * r + 1 : ℕ) : ℝ) ≤ 6 * S + 3 := by
    have hceil_lt : (r : ℝ) < 3 * S + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith
  have hpow_exp : (1 + (n : ℝ) ^ 2) ^ (2 * r + 1) ≤
      Real.exp ((6 * S + 3) * (3 * Real.log (n : ℝ))) := by
    calc (1 + (n : ℝ) ^ 2) ^ (2 * r + 1)
        ≤ (Real.exp (3 * Real.log (n : ℝ))) ^ (2 * r + 1) :=
          pow_le_pow_left₀ (by positivity) h1n2_le _
      _ = Real.exp (((2 * r + 1 : ℕ) : ℝ) * (3 * Real.log (n : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((6 * S + 3) * (3 * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr_le (by linarith))
  have h6_le : (6 : ℝ) ≤ Real.exp 2 := by
    have h25 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith
  have hS_le2 : S ≤ 2 * (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
    calc S ≤ (n.divisors.card : ℝ) * (1 + Real.log (n : ℝ)) := hS_le
      _ ≤ (n.divisors.card : ℝ) * (2 * Real.log (n : ℝ)) := by nlinarith
      _ = 2 * (n.divisors.card : ℝ) * Real.log (n : ℝ) := by ring
  have hexp_sum :
      2 + 2 * S + (6 * S + 3) * (3 * Real.log (n : ℝ)) +
          2 * (n.divisors.card : ℝ) * Real.log (n : ℝ) ≤
        50 * (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hL : (2 : ℝ) ≤ Real.log (n : ℝ) := hlog_ge2
    have hT : (2 : ℝ) ≤ (n.divisors.card : ℝ) := htau_ge2
    have h1 : 2 * S ≤ 2 * (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h2 : 18 * S * Real.log (n : ℝ) ≤ 36 * (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      nlinarith
    have h3 : 9 * Real.log (n : ℝ) ≤ 5 * (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      nlinarith
    have h4 : 2 * (n.divisors.card : ℝ) * Real.log (n : ℝ) ≤
        (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h5 : (2 : ℝ) ≤ (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    linarith
  calc (K n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hK_le
    _ = (m : ℝ) * (P₀ : ℝ) := by simp [k]
    _ ≤ ((2 + M : ℕ) : ℝ) * (P₀ : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hm_lt)) (Nat.cast_nonneg P₀)
    _ ≤ (6 * Real.exp (2 * S) * (1 + (n : ℝ) ^ 2) ^ (2 * r + 1)) * (P₀ : ℝ) :=
        mul_le_mul_of_nonneg_right hM2_le (Nat.cast_nonneg P₀)
    _ ≤ (Real.exp 2 * Real.exp (2 * S) * Real.exp ((6 * S + 3) * (3 * Real.log (n : ℝ)))) *
          Real.exp (2 * (n.divisors.card : ℝ) * Real.log (n : ℝ)) := by
        apply mul_le_mul _ hP₀_exp (Nat.cast_nonneg P₀) (by positivity)
        apply mul_le_mul _ hpow_exp (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h6_le (Real.exp_pos _).le
    _ = Real.exp (2 + 2 * S + (6 * S + 3) * (3 * Real.log (n : ℝ)) +
          2 * (n.divisors.card : ℝ) * Real.log (n : ℝ)) := by
        simp only [← Real.exp_add]
    _ ≤ Real.exp (50 * (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
        Real.exp_le_exp.mpr hexp_sum

/- Section 6: Elementary Divisor Function Upper Bound -/

@[category API, AMS 11]
private lemma nat_succ_le_two_pow : ∀ e : ℕ, e + 1 ≤ 2 ^ e := by
  intro e
  induction e with
  | zero => norm_num
  | succ e ih =>
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    omega

@[category API, AMS 11]
private lemma divisors_card_split_bound {n : ℕ} (hn : 4 ≤ n) {X : ℝ} (hX : 2 ≤ X) :
    (n.divisors.card : ℝ) ≤
      Real.exp (X * Real.log (3 * Real.log (n : ℝ)) +
        Real.log 2 * Real.log (n : ℝ) / Real.log X) := by
  have hn0 : n ≠ 0 := by omega
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he4 h4)
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hprod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  set small : Finset ℕ := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ X)
  set large : Finset ℕ := n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ X)
  have hsplit : (n.divisors.card : ℝ) =
      (∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ)) *
        (∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ)) := by
    rw [hprod, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) ≤ X)]
  -- Bound small primes factor
  have hsmall_card : (small.card : ℝ) ≤ X := by
    have hsub : small ⊆ Finset.Icc 1 (Nat.floor X) := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp_le : (p : ℝ) ≤ X := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨hp_prime.one_le, Nat.le_floor hp_le⟩
    have hcard : small.card ≤ Nat.floor X := by
      calc small.card ≤ (Finset.Icc 1 (Nat.floor X)).card := Finset.card_le_card hsub
        _ = Nat.floor X := by simp
    exact le_trans (Nat.cast_le.mpr hcard) (Nat.floor_le (by linarith))
  have hsmall_bound :
      ∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ) ≤
        Real.exp (X * Real.log (3 * Real.log (n : ℝ))) := by
    have hfac_le : ∀ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
      intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpow_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      have hpow_le : 2 ^ n.factorization p ≤ n := by
        calc 2 ^ n.factorization p ≤ p ^ n.factorization p :=
              Nat.pow_le_pow_left hp_prime.two_le _
          _ ≤ n := Nat.le_of_dvd (by omega) hpow_dvd
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog_pow : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have hcast : ((2 ^ n.factorization p : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hpow_le
        have hlog := Real.log_le_log (by positivity) hcast
        rw [Nat.cast_pow, Real.log_pow] at hlog
        simpa using hlog
      have hf_le : (n.factorization p : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
      push_cast
      linarith
    have h3log_ge1 : (1 : ℝ) ≤ 3 * Real.log (n : ℝ) := by linarith
    have h3log_pos : 0 < 3 * Real.log (n : ℝ) := by linarith
    calc ∏ p ∈ small, ((n.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ _p ∈ small, (3 * Real.log (n : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) hfac_le
      _ = (3 * Real.log (n : ℝ)) ^ small.card := Finset.prod_const _
      _ = Real.exp ((small.card : ℝ) * Real.log (3 * Real.log (n : ℝ))) := by
          rw [Real.exp_nat_mul, Real.exp_log h3log_pos]
      _ ≤ Real.exp (X * Real.log (3 * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hsmall_card (Real.log_nonneg h3log_ge1))
  -- Bound large primes factor
  have hlarge_bound :
      ∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ) ≤
        Real.exp (Real.log 2 * Real.log (n : ℝ) / Real.log X) := by
    set θ : ℝ := Real.log 2 / Real.log X
    have hθ_nn : 0 ≤ θ := div_nonneg (Real.log_nonneg (by norm_num)) hlogX_pos.le
    have hterm : ∀ p ∈ large,
        ((n.factorization p + 1 : ℕ) : ℝ) ≤
          ((p ^ n.factorization p : ℕ) : ℝ) ^ θ := by
      intro p hp
      have hXltp : X < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have h2_le_pθ : (2 : ℝ) ≤ (p : ℝ) ^ θ := by
        have h2eq : (2 : ℝ) = X ^ θ := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < X)]
          have : Real.log X * (Real.log 2 / Real.log X) = Real.log 2 :=
            mul_div_cancel₀ _ hlogX_pos.ne'
          rw [this, Real.exp_log (by norm_num)]
        rw [h2eq]
        exact Real.rpow_le_rpow (by linarith) hXltp.le hθ_nn
      calc ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ ((2 ^ n.factorization p : ℕ) : ℝ) := Nat.cast_le.mpr (nat_succ_le_two_pow _)
        _ = (2 : ℝ) ^ n.factorization p := by push_cast; rfl
        _ ≤ ((p : ℝ) ^ θ) ^ n.factorization p := pow_le_pow_left₀ (by norm_num) h2_le_pθ _
        _ = ((p : ℝ) ^ n.factorization p) ^ θ := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ θ), ← Real.rpow_mul hp_pos.le,
              mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
        _ = ((p ^ n.factorization p : ℕ) : ℝ) ^ θ := by push_cast; rfl
    have hprod_le_n : ∏ p ∈ large, p ^ n.factorization p ≤ n := by
      have hdvd : ∏ p ∈ large, p ^ n.factorization p ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset large n.primeFactors (fun p => p ^ n.factorization p)
          (Finset.filter_subset _ _)
      have heq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
        Nat.prod_factorization_pow_eq_self hn0
      rw [heq] at hdvd
      exact Nat.le_of_dvd (by omega) hdvd
    calc ∏ p ∈ large, ((n.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ θ :=
          Finset.prod_le_prod (fun _ _ => by positivity) hterm
      _ = (∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ)) ^ θ := by
          rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
      _ ≤ (n : ℝ) ^ θ := by
          apply Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => by positivity)) _ hθ_nn
          have : ((∏ p ∈ large, p ^ n.factorization p : ℕ) : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr hprod_le_n
          simpa [Nat.cast_prod] using this
      _ = Real.exp (Real.log 2 * Real.log (n : ℝ) / Real.log X) := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
          congr 1
          simp only [θ]
          ring
  rw [hsplit, Real.exp_add]
  exact mul_le_mul hsmall_bound hlarge_bound (Finset.prod_nonneg (fun _ _ => by positivity))
    (Real.exp_pos _).le

/- Section 7: Asymptotic Limits and Final Assembly -/

@[category API, AMS 11]
private lemma tendsto_log_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

@[category API, AMS 11]
private lemma tendsto_log_log_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

@[category API, AMS 11]
private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

@[category API, AMS 11]
private lemma divisors_card_asymp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) ≤
        Real.exp ((Real.log 2 + δ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  have hLL := tendsto_log_log_nat
  set η : ℝ := min (1 / 2) (δ / (2 * (Real.log 2 + δ)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have hev_n4 : ∀ᶠ n : ℕ in atTop, 4 ≤ n := eventually_ge_atTop 4
  have hev_LL2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    hLL.eventually (eventually_ge_atTop 2)
  have hev_LLL : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) ≤ η / 3 := by
    have hcomp := tendsto_log_div_self.comp hLL
    exact hcomp.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < η / 3))
  have hev_X2 : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ≤ Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ 3 := by
    have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    have hcomp := hlim.comp tendsto_log_nat
    have hev_small := hcomp.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev_small, hev_LL2, tendsto_log_nat.eventually (eventually_gt_atTop 0)]
      with n hsm hLL2 hLpos
    have hLL3 : 0 < (Real.log (Real.log (n : ℝ))) ^ 3 := by positivity
    rw [le_div_iff₀ hLL3]
    have h1 : (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ) ≤ 1 / 2 := hsm
    rw [div_le_iff₀ hLpos] at h1
    linarith
  have hev_small_term : ∀ᶠ n : ℕ in atTop,
      (Real.log 3 + Real.log (Real.log (n : ℝ))) / (Real.log (Real.log (n : ℝ))) ^ 2 ≤ δ / 2 := by
    have hlim : Tendsto (fun y : ℝ => (Real.log 3 + y) / y ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log 3 / y ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h2 : Tendsto (fun y : ℝ => (1 : ℝ) / y) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      field_simp
    exact (hlim.comp hLL).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
  filter_upwards [hev_n4, hev_LL2, hev_LLL, hev_X2, hev_small_term,
    tendsto_log_nat.eventually (eventually_gt_atTop 0)]
    with n hn4 hLL2 hLLL hX2 hsm hLpos
  set L := Real.log (n : ℝ)
  set LL := Real.log L
  set X := L / LL ^ 3
  have hLL_pos : 0 < LL := by linarith
  have hbase := divisors_card_split_bound hn4 hX2
  have hlogX_ge : (1 - η) * LL ≤ Real.log X := by
    have hlogX_eq : Real.log X = LL - 3 * Real.log LL := by
      simp only [X]
      rw [Real.log_div hLpos.ne' (by positivity), Real.log_pow]
      ring
    have hLLL_le : Real.log LL ≤ (η / 3) * LL := by
      have := hLLL
      rw [div_le_iff₀ hLL_pos] at this
      exact this
    linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have hlarge_exp : Real.log 2 * L / Real.log X ≤ (Real.log 2 + δ / 2) * L / LL := by
    have h1 : Real.log 2 / (1 - η) ≤ Real.log 2 + δ / 2 := by
      rw [div_le_iff₀ h1mη_pos]
      have hη_le2 : η ≤ δ / (2 * (Real.log 2 + δ)) := min_le_right _ _
      have hmul : η * (2 * (Real.log 2 + δ)) ≤ δ :=
        (le_div_iff₀ (by positivity)).mp hη_le2
      nlinarith
    calc Real.log 2 * L / Real.log X
        ≤ Real.log 2 * L / ((1 - η) * LL) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogX_ge
      _ = (Real.log 2 / (1 - η)) * (L / LL) := by field_simp
      _ ≤ (Real.log 2 + δ / 2) * (L / LL) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.log 2 + δ / 2) * L / LL := by ring
  have hsmall_exp : X * Real.log (3 * L) ≤ (δ / 2) * L / LL := by
    have hlog3L : Real.log (3 * L) = Real.log 3 + LL := by
      rw [Real.log_mul (by norm_num) hLpos.ne']
    rw [hlog3L]
    calc X * (Real.log 3 + LL) = ((Real.log 3 + LL) / LL ^ 2) * (L / LL) := by
          simp only [X]; field_simp
      _ ≤ (δ / 2) * (L / LL) := mul_le_mul_of_nonneg_right hsm (by positivity)
      _ = (δ / 2) * L / LL := by ring
  calc (n.divisors.card : ℝ)
      ≤ Real.exp (X * Real.log (3 * L) + Real.log 2 * L / Real.log X) := hbase
    _ ≤ Real.exp ((δ / 2) * L / LL + (Real.log 2 + δ / 2) * L / LL) :=
        Real.exp_le_exp.mpr (add_le_add hsmall_exp hlarge_exp)
    _ = Real.exp ((Real.log 2 + δ) * L / LL) := by congr 1; ring

/-- Main theorem: matches `Erdos820.erdos_820.variants.two_pow_upper` with `c = Real.log 2`. -/
@[category API, AMS 11]
private theorem erdos_820_variants_two_pow_upper :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (K n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) := by
  refine ⟨Real.log 2, Real.log_pos (by norm_num), ?_⟩
  intro ε hε
  have hdiv := divisors_card_asymp (by positivity : 0 < ε / 2)
  have hev_n16 : ∀ᶠ n : ℕ in atTop, 16 ≤ n := eventually_ge_atTop 16
  have hev_Lpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) :=
    tendsto_log_nat.eventually (eventually_gt_atTop 0)
  have hev_LLpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) :=
    tendsto_log_log_nat.eventually (eventually_gt_atTop 0)
  have hev_poly : ∀ᶠ n : ℕ in atTop,
      50 * (Real.log (n : ℝ)) ^ 2 <
        Real.exp ((ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    have hlim : Tendsto (fun x : ℝ => (Real.log 50 + 2 * Real.log x) * Real.log x / x)
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log 50 * (Real.log x / x)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul tendsto_log_div_self
      have h2 : Tendsto (fun x : ℝ => 2 * ((Real.log x) ^ 2 / x)) atTop (nhds 0) := by
        have hsq : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
        simpa using tendsto_const_nhds.mul hsq
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      ring
    have hev_lt := (hlim.comp tendsto_log_nat).eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))
    filter_upwards [hev_lt, hev_Lpos, hev_LLpos] with n hlt hLpos hLLpos
    have h1 : Real.log 50 + 2 * Real.log (Real.log (n : ℝ)) <
        (ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      have hlt' : (Real.log 50 + 2 * Real.log (Real.log (n : ℝ))) *
          Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < ε / 2 := hlt
      rw [div_lt_iff₀ hLpos] at hlt'
      rw [lt_div_iff₀ hLLpos]
      linarith
    have h50eq : 50 * (Real.log (n : ℝ)) ^ 2 =
        Real.exp (Real.log 50 + 2 * Real.log (Real.log (n : ℝ))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num),
        show (2 : ℝ) * Real.log (Real.log (n : ℝ)) =
          ((2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) by norm_num,
        Real.exp_nat_mul, Real.exp_log hLpos]
    rw [h50eq]
    exact Real.exp_strictMono h1
  filter_upwards [hev_n16, hdiv, hev_poly, hev_Lpos, hev_LLpos] with n hn16 htau hpoly hLpos hLLpos
  have hK := K_le_exp_tau_log_sq hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hprod_lt :
      50 * (n.divisors.card : ℝ) * (Real.log (n : ℝ)) ^ 2 <
        (n : ℝ) ^ ((Real.log 2 + ε) / Real.log (Real.log (n : ℝ))) := by
    have htau_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
      have : 0 < n.divisors.card := Finset.card_pos.mpr
        ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
      exact_mod_cast this
    have hmul :
        (50 * (Real.log (n : ℝ)) ^ 2) * (n.divisors.card : ℝ) <
          Real.exp ((ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
            Real.exp ((Real.log 2 + ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      calc (50 * (Real.log (n : ℝ)) ^ 2) * (n.divisors.card : ℝ)
          < Real.exp ((ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
              (n.divisors.card : ℝ) := mul_lt_mul_of_pos_right hpoly htau_pos
        _ ≤ Real.exp ((ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
              Real.exp ((Real.log 2 + ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left htau (Real.exp_pos _).le
    have hrhs_eq :
        Real.exp ((ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
            Real.exp ((Real.log 2 + ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
          (n : ℝ) ^ ((Real.log 2 + ε) / Real.log (Real.log (n : ℝ))) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hn_pos]
      congr 1
      ring
    linarith
  exact lt_of_le_of_lt hK (Real.exp_strictMono hprod_lt)

end TwoPowUpperProof

/--
Let $K(n)$ be the smallest $k$ such that $(k^n-1, 2^n-1) = 1$. Does a similar upper bound hold
for $K(n)$? That is, is there a constant $c > 0$ such that, for all $\epsilon > 0$,
$$
K(n) < \exp\left(n^{(c+\epsilon)/\log\log n}\right)
$$
for all large enough $n$?

We read "similar" as an upper bound of the same shape, with its own constant $c$, which need
not be the same as in `Erdos820.erdos_820.variants.log_log_exponent`.

The answer is yes, with $c = \log 2$.
-/
@[category research solved, question, AMS 11]
theorem erdos_820.variants.two_pow_upper :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (K n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) :=
  TwoPowUpperProof.erdos_820_variants_two_pow_upper

/--
Erdős [Er74b] proved that there exists a constant $c > 0$ such that
$$
H(n) > \exp\left(n^{c/(\log\log n)^2}\right)
$$
for infinitely many $n$.
-/
@[category research solved, AMS 11]
theorem erdos_820.variants.erdos_lower :
    ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2)) < (H n : ℝ) := by
  sorry

end Erdos820
