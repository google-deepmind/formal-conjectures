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
# Erdős Problem 437

*References:*
- [erdosproblems.com/437](https://www.erdosproblems.com/437)
- [ErGr80] Erdős, P. and Graham, R., _Old and new problems and results in combinatorial number
  theory_. Monographies de L'Enseignement Mathematique (1980).
- [BPZ24] Bui, Hung M. and Pratt, Kyle and Zaharescu, Alexandru, _A problem of
  Erdős-Graham-Granville-Selfridge on integral points on hyperelliptic curves_. Math. Proc.
  Cambridge Philos. Soc. (2024), 309--323.
- [Ta24] Tao, Terence, _A result of Bui–Pratt–Zaharescu, and Erdős problem #437_. Blog post
  (2024).
-/

@[expose] public section

open Filter Real

namespace Erdos437

/-- The number of partial products $a_1, a_1a_2, \ldots, a_1\cdots a_k$ of a finite sequence
`a = [a₁, …, a_k]` which are squares. -/
def squarePartialProducts (a : List ℕ) : ℕ :=
  ((Finset.range a.length).filter fun i ↦ IsSquare (a.take (i + 1)).prod).card

/-- `L x` is the maximal number of square partial products of a sequence
$1\leq a_1<\cdots<a_k\leq x$. -/
noncomputable def L (x : ℕ) : ℕ :=
  sSup {m | ∃ a : List ℕ, a.Pairwise (· < ·) ∧ (∀ n ∈ a, n ∈ Finset.Icc 1 x) ∧
    squarePartialProducts a = m}

set_option linter.style.formal_proof_palomar false in
/--
Let $1\leq a_1<\cdots<a_k\leq x$. How many of the partial products
$a_1,a_1a_2,\ldots,a_1\cdots a_k$ can be squares? Is it true that, for any $\epsilon>0$, there can
be more than $x^{1-\epsilon}$ squares?

The answer is yes, which follows from work of Bui, Pratt, and Zaharescu [BPZ24], as noted by
Tao [Ta24].
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos437.lean#L746"]
theorem erdos_437 :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (1 - ε) < L x := by
  sorry

/--
Erdős and Graham write it is 'trivial' that there are $o(x)$ many such squares, although this is
not quite trivial, using Siegel's theorem.
-/
@[category research solved, AMS 11]
theorem erdos_437.variants.little_o :
    (fun x : ℕ ↦ (L x : ℝ)) =o[atTop] fun x : ℕ ↦ (x : ℝ) := by
  open Finset in
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hk₀ : 0 < k := Nat.cast_pos.mp ((by positivity : 0 < 4 / ε).trans hk)
  filter_upwards [eventually_ge_atTop ((k * 2 ^ k) * (k * 2 ^ k))] with x hx
  suffices L x ≤ x / k + 1 + (x.sqrt + 1) * 2 ^ k by
    have hb : L x * k ≤ 4 * x := by
      nlinarith [Nat.div_mul_le_self x k, Nat.sqrt_le x, Nat.sqrt_le_self x,
        Nat.mul_le_mul_right k this, Nat.mul_le_mul_left x.sqrt (Nat.le_sqrt.mpr hx),
        Nat.le_sqrt.mpr hx, Nat.le_mul_of_pos_right k (show 0 < 2 ^ k by positivity)]
    simp only [Real.norm_natCast]
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hk₀)
    nlinarith [show (L x : ℝ) * k ≤ 4 * x by exact_mod_cast hb,
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hk).le (Nat.cast_nonneg (α := ℝ) x)]
  apply csSup_le'
  rintro _ ⟨a, ha, h, rfl⟩
  let E := (range (x.sqrt + 1) ×ˢ (range k).powerset).image fun z ↦ a.idxOf (z.1 ^ 2 * z.2.prod id)
  refine (card_le_card_sdiff_add_card (t := E)).trans
    (add_le_add ?_ (card_image_le.trans (by simp)))
  rw [← card_range (x / k + 1)]
  refine card_le_card_of_injOn (fun i ↦ a.getD i 0 / k) ?_ (StrictMonoOn.injOn ?_)
  all_goals simp only [Set.MapsTo, StrictMonoOn, mem_coe, Finset.mem_sdiff, mem_filter, mem_range]
  · rintro i ⟨⟨hi, _⟩, _⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (h _ (List.getElem_mem hi))).2)
  rintro i ⟨⟨hi, si⟩, _⟩ j ⟨⟨hj, sj⟩, hj'⟩ hij
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  by_contra! hn
  obtain ⟨b, d, eq, hd⟩ := exists_sq_mul_squarefree a[j]
  obtain ⟨hl, hu⟩ := mem_Icc.mp (h _ (List.getElem_mem hj))
  refine hj' (mem_image.mpr ⟨(b, d.primeFactors), mem_product.mpr ⟨mem_range.mpr (by
    exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by nlinarith [Nat.pos_of_ne_zero hd.ne_zero]))),
    mem_powerset.mpr ?_⟩, by simp [id, Nat.prod_primeFactors_of_squarefree hd, eq, ha.nodup]⟩)
  intro p hp
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  let l := (a.drop (i + 1)).take (j - (i + 1))
  have ht : a.take j = a.take (i + 1) ++ l := by simp [l, ← List.take_add, Nat.add_sub_of_le hij]
  rw [List.take_succ_eq_append_getElem hj, ht, List.prod_append, List.prod_append,
    List.prod_singleton, ← eq, show (a.take (i + 1)).prod * l.prod * (b ^ 2 * d) =
      d * l.prod * ((a.take (i + 1)).prod * b ^ 2) by ac_rfl] at sj
  have hs := hd.dvd_of_isSquare_mul (IsSquare.of_mul_right (mul_ne_zero (List.prod_ne_zero
    fun hz ↦ by simpa using h 0 (List.mem_of_mem_take hz)) (by grind)) sj (si.mul ⟨b, sq b⟩))
  obtain ⟨y, hy, hpy⟩ := hp.prime.dvd_prod_iff.mp (hpd.trans hs)
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hy
  simp [l] at hr hpy
  have h₁ := ha.rel_getElem_of_lt hi (j := i + 1 + r) (by omega) (by omega)
  have h₂ := ha.rel_getElem_of_lt (i := i + 1 + r) (by omega) hj (by omega)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub (eq ▸ dvd_mul_of_dvd_right hpd _) hpy)
  have := Nat.lt_div_mul_add (a := a[j]) hk₀
  have := Nat.mul_le_of_le_div _ _ _ hn
  exact mem_range.mpr (by omega)

/--
Tao [Ta24] shows that, if $u(x)=(\log x\log\log x)^{1/2}$, then
$$x\exp(-(2^{1/2}+o(1))u(x)) \leq L(x) \leq x\exp(-(2^{-1/2}+o(1))u(x)).$$
-/
@[category research solved, AMS 11]
theorem erdos_437.variants.tao :
    ∃ o₁ o₂ : ℕ → ℝ, Tendsto o₁ atTop (nhds 0) ∧ Tendsto o₂ atTop (nhds 0) ∧
      ∀ᶠ x : ℕ in atTop,
        x * exp (-(√2 + o₁ x) * √(log x * log (log x))) ≤ L x ∧
        L x ≤ x * exp (-((√2)⁻¹ + o₂ x) * √(log x * log (log x))) := by
  sorry

end Erdos437
