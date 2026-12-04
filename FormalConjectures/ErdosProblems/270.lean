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
# Erdős Problem 270

*References:*
- [erdosproblems.com/270](https://www.erdosproblems.com/270)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [Ha75] Hansen, E. R., *A Table of Series and Products*. Prentice-Hall (1975), 87.
- [CrKo25] T. Crmarić and V. Kovač, *On the irrationality of certain super-polynomially decaying
  series*. arXiv:2504.18712 (2025).
- [Ko26] V. Kovač, [solution of the linear case](https://www.erdosproblems.com/forum/thread/270#post-7469)
  (2026).
-/

@[expose] public section

open Filter

namespace Erdos270

/-- The series $\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}$, indexed from $0$. -/
noncomputable def series (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

set_option linter.style.formal_proof_palomar false in
/--
Let $f(n)\to \infty$ as $n\to \infty$. Is it true that
$$\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}$$
is irrational?

Erdős and Graham [ErGr80] write 'the answer is almost surely in the affirmative if $f(n)$ is
assumed to be nondecreasing'. The case $f(n)=n$ was subsequently settled by Crmarić and Kovač
[Ko26]. Hansen [Ha75] has
shown that
$$\sum_n \frac{1}{\binom{2n}{n}}=\sum_n \frac{n!}{(n+1)\cdots (n+n)}=\frac{1}{3}+\frac{2\pi}{3^{5/2}}$$
is transcendental.

Crmarić and Kovač [CrKo25] have shown that the answer to this question is no in a strong sense:
for any $\alpha \in (0,\infty)$ there exists a function $f:\mathbb{N}\to\mathbb{N}$ such that
$f(n)\to \infty$ as $n\to\infty$ and
$$\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}=\alpha.$$
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos270.lean#L1027"]
theorem erdos_270 :
    ¬ ∀ f : ℕ → ℕ, Tendsto f atTop atTop → Irrational (series f) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Crmarić and Kovač [CrKo25]: for any $\alpha \in (0,\infty)$ there exists a function
$f:\mathbb{N}\to\mathbb{N}$ such that $f(n)\to \infty$ as $n\to\infty$ and
$$\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}=\alpha.$$
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos270.lean#L1009"]
theorem erdos_270.variants.every_value (α : ℝ) (hα : 0 < α) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      HasSum (fun n : ℕ => (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹) α := by
  sorry

/--
It is still possible that this sum is always irrational if $f$ is assumed to be non-decreasing;
Crmarić and Kovač [CrKo25] show that the set of the possible values of such a sum has Lebesgue
measure zero.
-/
@[category research open, question, AMS 11]
theorem erdos_270.variants.monotone :
    ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop → Irrational (series f) := by
  sorry

/-- The case $f(n)=n$ has a positive answer, as observed by Crmarić and Kovač [Ko26]:
$\sum_{n\geq 1} n!/(2n)!$ is irrational. -/
@[category research solved, question, AMS 11]
theorem erdos_270.variants.linear : Irrational (series id) := by
  let D : ℕ → ℕ := fun m ↦ ∏ i ∈ Finset.Icc (m + 1) (2 * m), i
  have hDp (m : ℕ) : 0 < D m :=
    Finset.prod_pos fun _ hi ↦ by have := (Finset.mem_Icc.mp hi).1; omega
  have hstep (m : ℕ) : D (m + 1) = 2 * (2 * m + 1) * D m := by
    have h1 : (m + 1) * D (m + 1) = ∏ i ∈ Finset.Icc (m + 1) (2 * m + 2), i := by
      rw [show Finset.Icc (m + 1) (2 * m + 2) =
          insert (m + 1) (Finset.Icc (m + 2) (2 * (m + 1))) by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega, Finset.prod_insert (by simp)]
    have h2 : ∏ i ∈ Finset.Icc (m + 1) (2 * m + 2), i = D m * (2 * m + 1) * (2 * m + 2) := by
      rw [show Finset.Icc (m + 1) (2 * m + 2) = insert (2 * m + 2)
        (insert (2 * m + 1) (Finset.Icc (m + 1) (2 * m))) by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.prod_insert (by simp), Finset.prod_insert (by simp)]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (by linarith)
  have hrec (N k : ℕ) (hN : 1 ≤ N) : D N ∣ D (N + k) ∧ 3 ^ k * D N ≤ D (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hstep]; exact ⟨dvd_mul_of_dvd_right ih.1 _,
        (show 3 ^ (k + 1) * D N = 3 * (3 ^ k * D N) by ring) ▸ Nat.mul_le_mul (by omega) ih.2⟩
  have hser : series id = ∑' n : ℕ, (D (n + 1) : ℝ)⁻¹ := by
    simp only [series, id_eq, D]; congr 1; ext n; congr 1
    rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega]; exact (Nat.cast_prod _ _).symm
  have hg : Summable fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable fun n : ℕ ↦ (D (n + 1) : ℝ)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (fun n ↦ by
      have hle : (3 : ℝ) ^ n * D 1 ≤ D (n + 1) := by
        rw [add_comm]; exact_mod_cast (hrec 1 n le_rfl).2
      rw [inv_pow, ← mul_inv]
      exact inv_anti₀ (mul_pos (Nat.cast_pos.mpr (hDp 1)) (by positivity)) (by linarith))
      (hg.mul_left _)
  rintro ⟨r, hr⟩
  let q := r.den; have hq : 1 ≤ q := r.pos
  have hqdvd : q ∣ D q :=
    dvd_trans (dvd_mul_left q 2) (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hsplit := congrArg ((D q : ℝ) * ·) (hsum.sum_add_tsum_nat_add q)
  rw [← hser, ← hr, mul_add, Finset.mul_sum, ← tsum_mul_left] at hsplit
  have htsum : Summable fun k : ℕ ↦ (D q : ℝ) * (D (k + q + 1) : ℝ)⁻¹ :=
    (hsum.comp_injective (add_left_injective q)).mul_left _
  have hpos : 0 < ∑' k : ℕ, (D q : ℝ) * (D (k + q + 1) : ℝ)⁻¹ :=
    htsum.tsum_pos (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))) 0
      (mul_pos (Nat.cast_pos.mpr (hDp _)) (inv_pos.mpr (Nat.cast_pos.mpr (hDp _))))
  have hlt : ∑' k : ℕ, (D q : ℝ) * (D (k + q + 1) : ℝ)⁻¹ < 1 := by
    have hle := htsum.tsum_le_tsum (fun k ↦ by
      have h1 : (3 : ℝ) ^ (k + 1) * D q ≤ D (k + q + 1) := by
        rw [show k + q + 1 = q + (k + 1) by omega]; exact_mod_cast (hrec q (k + 1) hq).2
      rw [← pow_succ', inv_pow, ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr (hDp _)),
        mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith) (hg.mul_left _)
    rw [tsum_mul_left (a := (3 : ℝ)⁻¹),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    linarith
  have hdiv {a b : ℕ} (hb : 0 < b) (h : b ∣ a) : (a : ℝ) * (b : ℝ)⁻¹ = ((a / b : ℕ) : ℝ) := by
    rw [show (a : ℝ) = ((a / b : ℕ) : ℝ) * b by exact_mod_cast (Nat.div_mul_cancel h).symm]
    field_simp [Nat.cast_ne_zero.mpr hb.ne']
  let k_lhs : ℕ := D q / q; let k_pref : ℕ := ∑ n ∈ Finset.range q, D q / D (n + 1)
  have hrat : (D q : ℝ) * (r : ℝ) = ((r.num * (k_lhs : ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def, div_eq_mul_inv, ← mul_assoc, mul_comm (D q : ℝ), mul_assoc,
      hdiv hq hqdvd, Int.cast_mul, Int.cast_natCast]
  have hpref : ∑ n ∈ Finset.range q, (D q : ℝ) * (D (n + 1) : ℝ)⁻¹ = (k_pref : ℝ) := by
    dsimp [k_pref]; rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ hdiv (hDp _) ?_
    have h1 : n + 1 ≤ q := by have := Finset.mem_range.mp hn; omega
    simpa [Nat.add_sub_of_le h1] using (hrec (n + 1) (q - (n + 1)) (by omega)).1
  let m : ℤ := r.num * (k_lhs : ℤ) - (k_pref : ℤ)
  have hm : (m : ℝ) = ∑' k : ℕ, (D q : ℝ) * (D (k + q + 1) : ℝ)⁻¹ := by
    dsimp [m]; rw [Int.cast_sub, Int.cast_natCast]; linarith [hsplit, hrat, hpref]
  have h1 : 0 < m := by exact_mod_cast hm ▸ hpos
  have h2 : m < 1 := by exact_mod_cast hm ▸ hlt
  omega

end Erdos270
