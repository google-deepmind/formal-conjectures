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
# Erdős Problem 818

*References:*
- [erdosproblems.com/818](https://www.erdosproblems.com/818)
- [So09d] Solymosi, József, *Bounding multiplicative energy by the sumset*. Adv. Math. (2009),
  402-408.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos818

set_option linter.style.formal_proof_palomar false in
/--
Let $A$ be a finite set of integers such that $\lvert A+A\rvert \ll \lvert A\rvert$. Is it true that
$$\lvert AA\rvert \gg \frac{\lvert A\rvert^2}{(\log \lvert A\rvert)^C}$$
for some constant $C>0$?

This was proved by Solymosi [So09d], in the strong form
$$\lvert AA\rvert \gg \frac{\lvert A\rvert^2}{\log \lvert A\rvert}.$$
See also [52].
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos818.lean"]
theorem erdos_818 :
    ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, 2 ≤ A.card → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
        c * (A.card : ℝ) ^ 2 / (Real.log (A.card : ℝ)) ^ C ≤ ((A * A).card : ℝ) := by
  sorry

/--
This was proved by Solymosi [So09d], in the strong form
$$\lvert AA\rvert \gg \frac{\lvert A\rvert^2}{\log \lvert A\rvert}.$$
-/
@[category research solved, AMS 5 11]
theorem erdos_818.variants.solymosi :
    ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, 2 ≤ A.card → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
        c * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) ≤ ((A * A).card : ℝ) := by
  exact open Finset in fun K hK ↦ ⟨1 / (256 * (1 + K ^ 2)), by positivity, fun A ha hK' ↦ by
    obtain ⟨s, hs⟩ : ∃ s : ℚ, A.card ≤ 4 * (A.filter fun a : ℤ ↦ 0 < s * a).card := by
      have t := card_le_card (show A ⊆ insert 0 (A.filter (0 < ·) ∪ A.filter (· < 0)) by grind)
      exact (by grind only [card_insert_le, card_union_le] : A.card ≤ 4 * (A.filter (0 < ·)).card ∨
        A.card ≤ 4 * (A.filter (· < 0)).card).elim (fun h ↦ ⟨1, by simpa⟩) fun h ↦ ⟨-1, by simpa⟩
    set B := A.filter fun a : ℤ ↦ 0 < s * a
    let P := B ×ˢ A
    let r (p : ℤ × ℤ) := p.2 / (s * p.1)
    have hx (p) (h : p ∈ P) : 0 < s * p.1 := (mem_filter.mp (mem_product.mp h).1).2
    have hy (p) (h : p ∈ P) : r p * (s * p.1) = p.2 := div_mul_cancel₀ _ (hx p h).ne'
    let F u := P.filter fun p ↦ r p = u
    let k u := Nat.log 2 (F u).card
    choose! v hv using fun p (hp : p ∈ P) ↦ show ∃ v, (F v).card ≠ 0 ∧ k (r p) = k v ∧
        r p ≤ v ∧ ∀ z ∈ P, k (r z) = k (r p) → r p < r z → r p < v ∧ v ≤ r z from by
      by_cases h : (P.filter fun z ↦ k (r z) = k (r p) ∧ r p < r z).Nonempty
      · obtain ⟨z, hz, hmin⟩ := exists_min_image _ r h
        exact ⟨r z, card_ne_zero.mpr ⟨z, by grind⟩, by grind -ring -zetaDelta only [mem_filter]⟩
      exact ⟨r p, card_ne_zero.mpr ⟨p, by grind⟩, by grind -zetaDelta only [filter_nonempty_iff]⟩
    have he : B.mulEnergy A ≤ 2 * (P.sigma fun p ↦ F (v p)).card := by
      refine le_trans (b := (P.sigma fun p ↦ F (r p)).card) ?_ ?_
      · refine card_le_card_of_injOn (fun ⟨⟨a, b⟩, c, d⟩ ↦ ⟨(a, d), (b, c)⟩) ?_ ?_
        all_goals simp only [Set.InjOn, Set.MapsTo, mem_coe, mem_sigma, F, P, B]
        all_goals qify [mem_filter, mem_product, r, Sigma.mk.injEq, heq_eq_eq, Prod.ext_iff]
        all_goals grind -zetaDelta only
      rw [card_sigma, card_sigma, mul_sum]
      refine sum_le_sum fun p hp ↦ (Nat.log_monotone (b := 2)).reflect_lt ?_ |>.le
      simpa [mul_comm 2, Nat.log_mul_base Nat.one_lt_two (hv p hp).1] using (hv p hp).2.1.le
    have inj : (P.sigma fun p ↦ F (v p)).card ≤ (range (Nat.log 2 (A.card ^ 2) + 1) ×ˢ
        (A ×ˢ A).disjSum ((A + A) ×ˢ (A + A))).card := by
      refine card_le_card_of_injOn (fun ⟨p, q⟩ ↦ (k (r p), if r q = r p then Sum.inl (p.1, q.1)
        else Sum.inr (p + q))) (fun ⟨p, q⟩ h ↦ ?_) (fun ⟨p, q⟩ h ⟨a, b⟩ h' e ↦ ?_)
      · simp [F, apply_ite, show k (r p) ≤ Nat.log 2 (A.card ^ 2) from Nat.log_mono_right
          (by simpa [sq] using card_le_card (show F (r p) ⊆ A ×ˢ A by grind -ring))] at h ⊢
        grind -ring only [mem_product, mem_filter, add_mem_add]
      simp [F, ite_eq_iff, eq_ite_iff, Sigma.mk.injEq] at h h' e ⊢
      have sep (p q) (h : p ∈ P) (i : q ∈ P) : r p < r q → r p < r (p + q) ∧ r (p + q) < r q := by
        simp [r, mul_add, div_lt_div_iff₀, hx p h, hx q i, add_pos (hx p h) (hx q i), add_mul]
      have hr : r p = r a ∧ r q = r b := by grind -ring -zetaDelta only
      qify [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e ⊢
      grind -zetaDelta only
    have h := le_card_mul_mul_mulEnergy B A
    grw [card_le_card (mul_subset_mul_right (show B ⊆ A from filter_subset _ _)), he, inj] at h
    rify [card_product, card_range, card_disjSum] at h ha hs
    have hl : (Nat.log 2 (A.card ^ 2) : ℝ) + 1 ≤ 8 * Real.log A.card := by
      have t := Real.natLog_le_logb (A.card ^ 2) 2
      norm_num [Real.logb, Real.log_pow, le_div_iff₀ (by positivity : 0 < Real.log 2)] at t
      nlinarith only [t, Real.log_two_gt_d9, Real.log_le_log (by norm_num) ha]
    grw [hl, hK', hK'] at h
    field_simp [Real.log_pos (by linarith only [ha] : (1 : ℝ) < A.card)]
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (A.card : ℝ) ^ 2)
    nlinarith only [h, pow_le_pow_left₀ (by positivity) hs 2, sq_nonneg (A.card : ℝ)]⟩

end Erdos818
