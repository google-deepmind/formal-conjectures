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
# Erdős Problem 191

*References:*
- [erdosproblems.com/191](https://www.erdosproblems.com/191)
- [ErGr79] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory: van der Waerden's theorem and related topics*. Enseign. Math. (1979), 325-344.
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [Er81] Erdős, P., *On the combinatorial problems which I would most like to see solved*.
  Combinatorica (1981), 25-42.
- [Er82e] Erdős, Paul, *Some of my favourite problems which recently have been solved*. (1982),
  59--79.
- [Ro03] Rödl, Vojtěch, *On homogeneous sets of positive integers*. J. Combin. Theory Ser. A
  (2003), 229-240.
- [CFS13] Conlon, David and Fox, Jacob and Sudakov, Benny, *Two extensions of Ramsey's theorem*.
  Duke Math. J. (2013), 2903-2927.
-/

@[expose] public section

open Filter

namespace Erdos191

set_option linter.style.formal_proof_palomar false in
/--
Let $C>0$ be arbitrary. Is it true that, if $n$ is sufficiently large depending on $C$, then in
any $2$-colouring of $\binom{\{2,\ldots,n\}}{2}$ there exists some $X\subseteq \{2,\ldots,n\}$
such that $\binom{X}{2}$ is monochromatic and
$$\sum_{x\in X}\frac{1}{\log x}\geq C?$$

The answer is yes, which was proved by Rödl [Ro03]. In the same article Rödl also proved a lower
bound for this problem, constructing, for all $n$, a $2$-colouring of $\binom{\{2,\ldots,n\}}{2}$
such that if $X\subseteq \{2,\ldots,n\}$ is such that $\binom{X}{2}$ is monochromatic then
$$\sum_{x\in X}\frac{1}{\log x}\ll \log\log\log n.$$
In the same paper Rödl proves that the answer to the main problem is negative if we consider
$3$-colourings.

This bound is best possible, as proved by Conlon, Fox, and Sudakov [CFS13], who proved that, if
$n$ is sufficiently large, then in any $2$-colouring of $\binom{\{2,\ldots,n\}}{2}$ there exists
some $X\subseteq \{2,\ldots,n\}$ such that $\binom{X}{2}$ is monochromatic and
$$\sum_{x\in X}\frac{1}{\log x}\geq 2^{-8}\log\log\log n.$$

A $2$-colouring of the pairs of $\{2,\ldots,n\}$ is a graph `G` on this vertex set; a
monochromatic set is a clique or an independent set of `G`.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos191.lean#L1272"]
theorem erdos_191 : ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Finset.Icc 2 n), ∃ X : Finset (Finset.Icc 2 n),
      (G.IsClique X ∨ G.IsIndepSet X) ∧ C ≤ ∑ x ∈ X, 1 / Real.log (x : ℕ) := by
  sorry

/--
Conlon, Fox, and Sudakov [CFS13] proved that, if $n$ is sufficiently large, then in any
$2$-colouring of $\binom{\{2,\ldots,n\}}{2}$ there exists some $X\subseteq \{2,\ldots,n\}$ such
that $\binom{X}{2}$ is monochromatic and
$$\sum_{x\in X}\frac{1}{\log x}\geq 2^{-8}\log\log\log n.$$
-/
@[category research solved, AMS 5]
theorem erdos_191.variants.conlon_fox_sudakov : ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Finset.Icc 2 n), ∃ X : Finset (Finset.Icc 2 n),
      (G.IsClique X ∨ G.IsIndepSet X) ∧
        2 ^ (-8 : ℤ) * Real.log (Real.log (Real.log n)) ≤ ∑ x ∈ X, 1 / Real.log (x : ℕ) := by
  sorry

/--
Rödl [Ro03] constructed, for all $n$, a $2$-colouring of $\binom{\{2,\ldots,n\}}{2}$ such that
if $X\subseteq \{2,\ldots,n\}$ is such that $\binom{X}{2}$ is monochromatic then
$$\sum_{x\in X}\frac{1}{\log x}\ll \log\log\log n.$$
-/
@[category research solved, AMS 5]
theorem erdos_191.variants.rodl_upper : ∃ c : ℝ, ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Finset.Icc 2 n), ∀ X : Finset (Finset.Icc 2 n),
      G.IsClique X ∨ G.IsIndepSet X →
        ∑ x ∈ X, 1 / Real.log (x : ℕ) ≤ c * Real.log (Real.log (Real.log n)) := by
  exact open Finset Real SimpleGraph in ⟨1000, eventually_atTop.2 ⟨4^4^4, fun n hn ↦ by
    choose E h using show ∀ m : ℕ, ∃ E : Finset (ℕ × ℕ), ∀ s : Finset ℕ, (∀ i ∈ s, i < 4^m) →
      ∀ b : Prop, (∀ i ∈ s, ∀ j ∈ s, i < j → ((i,j) ∈ E ↔ b)) → s.card ≤ 4*m+3 from fun m ↦ by
      let T (s : Finset ℕ) := {x ∈ s ×ˢ s | x.1 < x.2}
      let U := range (4^m+4*m+4) ×ˢ range (4^m+4*m+4)
      by_contra! h
      have H : U.powerset ⊆ ((range (4^m)).powersetCard (4*m+4)).biUnion
          (fun s ↦ Icc (T s) U ∪ (U \ T s).powerset) := fun E hE ↦ by
        obtain ⟨s,hs,b,hb,hn⟩ := h E
        obtain ⟨t,ht,he⟩ := exists_subset_card_eq hn
        exact mem_biUnion.mpr ⟨t, by grind, by grind⟩
      have J := (card_le_card H).trans (card_biUnion_le_card_mul _ _ (2^(U.card-(4*m+4).choose 2+1))
        fun s hs ↦ (card_union_le ..).trans (by rw [card_Icc_finset (by grind), card_powerset,
          card_sdiff_of_subset (by grind), show (T s).card = _ from card_product_filter_lt,
          (mem_powersetCard.mp hs).2, pow_succ, mul_two]))
      grw [card_powerset, card_powersetCard, card_range, Nat.choose_le_pow] at J
      rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add, Nat.pow_le_pow_iff_right (by
        decide), Nat.choose_two_right, show U.card = _ from card_product .., card_range] at J
      grind
    let L := Nat.log 4
    have M : Monotone L := Nat.log_monotone
    have le (x : ℕ) : (L x : ℝ) ≤ log x := (natLog_le_logb x 4).trans (div_le_self
      (log_natCast_nonneg x) ((le_log_iff_exp_le (by norm_num)).2 (by grind [exp_one_lt_three])))
    let f (i : Icc 2 n) := L (L i)
    have hm : 1 ≤ L (L (L n)) := le_trans (by decide) (M (M (M hn)))
    have hl := (le _).trans (log_le_log (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) (M (M hn))))
      ((le _).trans (log_le_log (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) (M hn))) (le n))))
    let G := fromRel fun i j ↦ if f i = f j then i.val < j.val ∧ (i.val,j.val) ∈ E (4^(f i+1))
      else f i < f j ∧ (f i,f j) ∈ E (L (L (L n))+1)
    refine ⟨G, fun X hX ↦ ?_⟩
    obtain ⟨b,hb⟩ : ∃ b : Prop, ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (G.Adj i j ↔ b) := hX.elim
      (fun a ↦ ⟨True, fun _ u _ v w ↦ iff_true_intro (a u v w)⟩)
      (fun a ↦ ⟨False, fun _ u _ v w ↦ iff_false_intro ((isIndepSet_iff G).mp a u v w)⟩)
    simp only [G, fromRel_adj, ne_eq, ← Subtype.val_inj] at hb
    have ub {i j : ℕ} (h : L i < j) := Nat.lt_pow_of_log_lt (by decide : 1 < 4) h
    have H := h (L (L (L n))+1) (X.image f) (forall_mem_image.mpr fun i _ ↦
      ub (Nat.lt_succ_of_le (M (M (M (mem_Icc.mp i.prop).2))))) b (by grind -linarith [-Subtype])
    rw [← sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem f hi)]
    refine (sum_le_card_nsmul _ _ 60 fun j hj ↦ ?_).trans (by
      grw [nsmul_eq_mul, ← hl]
      exact_mod_cast (show (X.image f).card*60 ≤ 1000*L (L (L n)) by omega))
    let Y := X.filter fun i ↦ f i = j
    have d := h (4^(j+1)) (Y.image Subtype.val) (forall_mem_image.mpr fun i hi ↦ ub (ub
      (Nat.lt_succ_of_le (mem_filter.mp hi).2.le))) b (by grind -linarith [-Subtype])
    rw [card_image_of_injective _ Subtype.val_injective, pow_succ] at d
    refine (sum_le_card_nsmul _ _ (3 / (4:ℝ)^j) fun i hi ↦ ?_).trans ?_
    · have a := log_le_log (by norm_num) (show (2:ℝ) ≤ i.1 by exact_mod_cast (mem_Icc.mp i.prop).1)
      rw [div_le_div_iff₀ (by linarith [log_two_gt_d9]) (by positivity), ← (mem_filter.mp hi).2]
      linarith [le i,log_two_gt_d9,show 4^f i ≤ (L i:ℝ)+1 from mod_cast Nat.pow_log_le_add_one ..]
    rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact_mod_cast (show Y.card * 3 ≤ 60 * 4^j by linarith [Nat.one_le_pow j 4 (by decide)])⟩⟩

/--
Rödl [Ro03] proved that the answer to [erdős_191](https://www.erdosproblems.com/191) is negative
if we consider $3$-colourings: there is a constant $C$ such that for every $n$ some $3$-colouring
of $\binom{\{2,\ldots,n\}}{2}$ has $\sum_{x\in X}\frac{1}{\log x} < C$ for every monochromatic
$X$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000055"]
theorem erdos_191.variants.three_colours : ∃ C : ℝ, ∀ n : ℕ,
    ∃ c : Sym2 (Finset.Icc 2 n) → Fin 3, ∀ X : Finset (Finset.Icc 2 n),
      (∃ i : Fin 3, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c s(x, y) = i) →
        ∑ x ∈ X, 1 / Real.log (x : ℕ) < C := by
  sorry

end Erdos191
