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
# Ben Green's Open Problem 29

*References:*
- [Ben Green's Open Problem 29](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.29)
- [Gr12] Green, Ben. "What is... an approximate group." Notices Amer. Math. Soc 59.5 (2012): 655-656.
- [Br13] Breuillard, Emmanuel, Ben Green, and Terence Tao. "Small doubling in groups."
  Erdős Centennial. Berlin, Heidelberg: Springer Berlin Heidelberg, 2013. 129-151.
  [arXiv:1301.7718](https://arxiv.org/abs/1301.7718)
- [Sa10] Sanders, Tom. "On a nonabelian Balog–Szemerédi-type lemma." Journal of the Australian
  Mathematical Society 89.1 (2010): 127-132.
- [CrSi10] Croot, Ernie, and Olof Sisask. "A probabilistic technique for finding almost-periods of
  convolutions." Geometric and functional analysis 20.6 (2010): 1367-1396.

The printed Problem 29 includes the stronger hypothesis `S ⊆ A`; that strengthened variant is
false (see `green_29.subset_counterexample`). The open problem is the version without `S ⊆ A`,
following [Br13, Theorem 6.5 and Problem 6.6].
-/

@[expose] public section

open scoped Pointwise

namespace Green29

/-- **Ben Green's Open Problem 29 / [Br13, Problem 6.6].**
Suppose that $A$ is a $K$-approximate group (not necessarily abelian). Can one find a set
$S$ (not necessarily contained in $A$) with $|S| \gg K^{-O(1)} |A|$ and $S^8 \subseteq A^4$?

The stronger variant requiring $S \subseteq A$ is false; see `green_29.subset_counterexample`.
The known result with $|S| \gg_K |A|$ is `green_29.variant`. -/
@[category research open, question, AMS 20]
theorem green_29 :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (K : ℝ) (A : Finset G),
        1 ≤ K → IsApproximateSubgroup K (A : Set G) →
          ∃ S : Finset G, C * K ^ (-c) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
            S ^ 8 ⊆ A ^ 4 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The strengthened variant of Green's Problem 29 requiring $S \subseteq A$ is false.
A counterexample is given, for arbitrarily large finite groups $H$, by
$A = (\{-1\} \times H) \cup (\{1\} \times H) \cup \{(0, 1)\}$ in $\mathbb{Z} \times H$. -/
@[category research solved, question, AMS 20,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/green-29-counterexample/blob/1cbf80c3d5a333b2b79c203c0d60129924c8c712/lean/Green29FC.lean#L280-L287"]
theorem green_29.subset_counterexample :
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (K : ℝ) (A : Finset G),
        1 ≤ K → IsApproximateSubgroup K (A : Set G) →
          ∃ S ⊆ A, C * K ^ (-c) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
          S ^ 8 ⊆ A ^ 4 := by
  sorry

/-- The known result [Br13, Theorem 6.5; CrSi10; Sa10]: for each $K$ there is $c(K) > 0$
such that every $K$-approximate group $A$ has a set $S$ (not necessarily contained in $A$) with
$|S| \ge c(K)|A|$ and $S^8 \subseteq A^4$. The open problem asks whether $c(K)$ can be bounded
below by $C K^{-c}$ for absolute constants $C, c > 0$. -/
@[category research solved, AMS 20]
theorem green_29.variant :
    ∀ K : ℝ, 1 ≤ K →
      ∃ c : ℝ, 0 < c ∧ -- Allow c to depend on K.
        ∀ {G : Type*} [Group G] [DecidableEq G] (A : Finset G),
          IsApproximateSubgroup K (A : Set G) →
            ∃ S : Finset G, -- No S ⊆ A requirement in this variant.
              c * (A.card : ℝ) ≤ (S.card : ℝ) ∧
              S ^ 8 ⊆ A ^ 4 := by
  open Finset in
  refine fun K _ => (exists_nat_gt K).elim fun L hL => ?_
  have aux (m k : ℕ) : ∃ d : ℕ, ∀ {G : Type _} [Group G] [DecidableEq G] (A B : Finset G),
      A⁻¹ = A → #(A * A) ≤ L * #A → B ⊆ A → #A ≤ k * #B → 9 * #(B * A) < m * #A →
      ∃ S : Finset G, #A ≤ d * #S ∧ S ^ 8 ⊆ A ^ 4 := by
    induction m generalizing k with | zero => exact ⟨1, by simp⟩ | succ m ih =>
      let t := (L + 1) * k ^ 2
      refine (ih t).elim fun d ih => ⟨d + t, fun {G} _ _ A B hi hA hB hk hm => ?_⟩
      let C := B * A
      let S := (A * A).filter fun x => #A ≤ t * B.convolution B⁻¹ x
      have ha := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hm)
      have hb : #A ≤ #C := card_le_card_mul_left (card_pos.mp (by nlinarith))
      rcases em (∃ x ∈ S, #A < 9 * #(C \ x • C)) with ⟨x, hx, h⟩ | h
      · have hc : (B ∩ x • B) * A ⊆ C ∩ x • C := by
          simpa only [smul_mul_assoc] using inter_mul_subset (s₁ := B) (s₂ := x • B) (t := A)
        obtain ⟨T, hT, ht⟩ := ih A (B ∩ x • B) hi hA (inter_subset_left.trans hB)
          (by simpa only [card_inter_smul] using (mem_filter.mp hx).2)
          (by nlinarith [card_le_card hc, card_sdiff_add_card_inter C (x • C)])
        exact ⟨T, by nlinarith, ht⟩
      refine ⟨S, le_trans (b := t * #S) (Nat.le_of_mul_le_mul_right ?_ ha) (by nlinarith), ?_⟩
      · have he := sum_le_sum (s := A * A) fun x _ => show t * B.convolution B⁻¹ x ≤
            A.card + if #A ≤ t * B.convolution B⁻¹ x then t * #A else 0 from by
          have := Nat.mul_le_mul_left t ((@convolution_le_card_left _ _ _ B B⁻¹ x).trans
            (card_le_card hB))
          grind only
        have hh := card_eq_sum_card_fiberwise (s := B ×ˢ B⁻¹) (t := A * A) (f := fun p => p.1 * p.2)
          fun p hp => mul_mem_mul (hB (mem_product.mp hp).1)
            (hi ▸ inv_subset_inv hB (mem_product.mp hp).2)
        simp only [card_product, card_inv, card_mul_eq] at hh
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, ← mul_sum, ← hh,
          smul_eq_mul, smul_eq_mul] at he
        unfold S t at *
        linarith [Nat.mul_le_mul_right #A hA, Nat.mul_le_mul_left (L+1) (Nat.pow_le_pow_left hk 2)]
      · have bound (n : ℕ) : ∀ y ∈ S ^ n, 9 * #(C \ y • C) ≤ n * #A := by
          induction n with | zero => simp | succ n ih =>
            simp only [pow_succ', mem_mul, forall_exists_index, and_imp]
            rintro _ a ha b hb rfl
            have e := (card_le_card (sdiff_triangle C (a • C) (a • b • C))).trans (card_union_le ..)
            rw [← smul_finset_sdiff, card_smul_finset, ← mul_smul] at e
            nlinarith [le_of_not_gt (fun e => h ⟨a, ha, e⟩), ih b hb]
        have hc : C ⊆ A * A := mul_subset_mul_right hB
        rw [show A ^ 4 = A * A * (A * A)⁻¹ by rw [mul_inv_rev, hi, ← sq A, ← pow_add]]
        refine fun x hx => mul_subset_mul hc (inv_subset_inv hc) (convolution_pos.mp ?_)
        linarith [bound 8 x hx, card_sdiff_add_card_inter C (x • C), card_inter_smul C C x]
  refine (aux (9 * L + 1) 1).elim fun d hd => ⟨(↑d + 1)⁻¹, by positivity, fun {G} _ _ A hA => ?_⟩
  have h : #(A * A) ≤ L * #A := by
    exact_mod_cast hA.card_mul_self_le.trans (mul_le_mul_of_nonneg_right hL.le (by positivity))
  obtain ⟨S, hs, hS⟩ := hd A A (coe_injective (by rw [coe_inv, hA.inv_eq_self])) h
    (by rfl) (by simp) (by nlinarith [card_pos.mpr (show A.Nonempty from ⟨1, hA.one_mem⟩)])
  exact ⟨S, (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ↑d + 1)).mpr
    (by exact_mod_cast hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ d))), hS⟩

end Green29
