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
# The Berry–Tabor level-spacing conjecture for rectangular billiards

Berry and Tabor conjectured that the local eigenvalue statistics of a generic classically
integrable quantum system agree with those of a Poisson point process. For the Dirichlet
Laplacian on the rectangle $[0,1] \times [0,\alpha^{-1/2}]$, the eigenvalues are
$\pi^2(m^2 + \alpha n^2)$ with $m,n \ge 1$. Weyl's law says that the number of such values up to
$T$ is asymptotic to $\frac{\pi}{4\sqrt{\alpha}} T$. The unfolded spectrum
$\xi_0(\alpha) \le \xi_1(\alpha) \le \cdots$ is the ordered multiset of values
$\frac{\pi}{4\sqrt{\alpha}}(m^2 + \alpha n^2)$, and has mean spacing $1$.

The nearest-neighbour spacing distribution is the empirical law of
$\xi_{j+1}(\alpha) - \xi_j(\alpha)$. The conjecture asserts that for Lebesgue-almost every
$\alpha > 0$ this distribution converges to the exponential law $1 - e^{-s}$.

The square case $\alpha = 1$ is excluded by the almost-everywhere quantifier: its spacings do not
converge to the exponential law. Pair correlation is known for almost every $\alpha$ by Sarnak,
and for explicit Diophantine ratios by Eskin, Margulis and Mozes. Kim, Marklof and Welsh proved
the pair-correlation form in dimension $3$ under a Diophantine hypothesis. The nearest-neighbour
spacing law remains open in dimension $2$.

*References:*
- [BT77] M. V. Berry and M. Tabor, *Level clustering in the regular spectrum*, Proc. Roy. Soc.
  London Ser. A 356 (1977), 375–394.
- [Sa97] P. Sarnak, *Values at integers of binary quadratic forms*, Harmonic analysis and number
  theory (Montreal, 1996), CMS Conf. Proc. 21 (1997), 181–203.
- [EMM05] A. Eskin, G. Margulis and S. Mozes, *Quadratic forms of signature $(2,2)$ and eigenvalue
  spacings on rectangular 2-tori*, Ann. of Math. 161 (2005), 679–725.
- [Ma00] J. Marklof, *The Berry–Tabor conjecture*, European Congress of Mathematics, Vol. II
  (Barcelona, 2000), 421–427.
- [KMW26] W. Kim, J. Marklof and M. Welsh, *Values of ternary quadratic forms at integers and the
  Berry–Tabor conjecture for 3-tori*, Invent. Math. (2026). arXiv:2601.03209.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace BerryTaborLevelSpacing

/-- The Weyl constant $\pi / (4\sqrt{\alpha})$. -/
noncomputable def unfoldingConstant (α : ℝ) : ℝ :=
  Real.pi / (4 * Real.sqrt α)

/-- The quadratic value $m^2 + \alpha n^2$. -/
noncomputable def quadraticValue (α : ℝ) (m n : ℕ) : ℝ :=
  (m : ℝ) ^ 2 + α * (n : ℝ) ^ 2

/-- The unfolded eigenvalue attached to the mode $(m,n)$. -/
noncomputable def unfoldedValue (α : ℝ) (m n : ℕ) : ℝ :=
  unfoldingConstant α * quadraticValue α m n

/-- A coordinate bound large enough to contain every mode with $m^2 + \alpha n^2 \le R$. -/
noncomputable def coordBound (α R : ℝ) : ℕ :=
  Nat.ceil (max R (R / α)) + 1

/-- The finite set of positive modes whose unfolded value is at most $T$. -/
noncomputable def candidatePairs (α T : ℝ) : Finset (ℕ × ℕ) :=
  open scoped Classical in
  let R := T / unfoldingConstant α
  ((Finset.Icc 1 (coordBound α (max R 0))) ×ˢ
      (Finset.Icc 1 (coordBound α (max R 0)))).filter fun p =>
    unfoldedValue α p.1 p.2 ≤ T

/-- The number of unfolded eigenvalues at most $T$, counted with multiplicity. -/
noncomputable def unfoldedCount (α T : ℝ) : ℕ :=
  (candidatePairs α T).card

/-- The $j$-th unfolded eigenvalue, indexed from $0$. -/
noncomputable def unfoldedEigenvalue (α : ℝ) (j : ℕ) : ℝ :=
  sInf {T : ℝ | j + 1 ≤ unfoldedCount α T}

/-- The empirical nearest-neighbour spacing distribution of the first $N$ gaps. -/
noncomputable def levelSpacingCDF (α : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  open scoped Classical in
  (((Finset.range N).filter fun j =>
      unfoldedEigenvalue α (j + 1) - unfoldedEigenvalue α j ≤ s).card : ℝ) / N

@[category API, AMS 11]
lemma unfoldingConstant_pos {α : ℝ} (hα : 0 < α) : 0 < unfoldingConstant α := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  exact div_pos Real.pi_pos (mul_pos (by norm_num) hsqrt)

@[category API, AMS 11]
lemma quadraticValue_ge_ground {α : ℝ} (hα : 0 < α) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1 + α ≤ quadraticValue α m n := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  dsimp [quadraticValue]
  nlinarith

@[category API, AMS 11]
lemma unfoldedValue_ge_ground {α : ℝ} (hα : 0 < α) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    unfoldingConstant α * (1 + α) ≤ unfoldedValue α m n := by
  have hc := unfoldingConstant_pos hα
  exact mul_le_mul_of_nonneg_left (quadraticValue_ge_ground hα hm hn) hc.le

@[category API, AMS 11]
lemma unfoldedValue_ground (α : ℝ) :
    unfoldedValue α 1 1 = unfoldingConstant α * (1 + α) := by
  simp [unfoldedValue, quadraticValue]

@[category API, AMS 11]
lemma nat_le_coordBound {α R : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ max R (R / α)) :
    k ≤ coordBound α R := by
  have hceil : max R (R / α) ≤ (Nat.ceil (max R (R / α)) : ℝ) := Nat.le_ceil _
  have : (k : ℝ) ≤ (Nat.ceil (max R (R / α)) : ℝ) := hk.trans hceil
  have hk' : k ≤ Nat.ceil (max R (R / α)) := by exact_mod_cast this
  exact hk'.trans (Nat.le_succ _)

@[category API, AMS 11]
lemma mem_candidatePairs_iff {α T : ℝ} (hα : 0 < α) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m, n) ∈ candidatePairs α T ↔ unfoldedValue α m n ≤ T := by
  classical
  constructor
  · intro h
    simp [candidatePairs] at h
    exact h.2
  · intro hval
    have hc := unfoldingConstant_pos hα
    have hground := unfoldedValue_ge_ground hα hm hn
    have hT : 0 ≤ T := le_trans (mul_nonneg hc.le (by linarith [hα.le])) (hground.trans hval)
    have hR : quadraticValue α m n ≤ T / unfoldingConstant α := by
      rwa [unfoldedValue, mul_comm, ← le_div_iff₀ hc] at hval
    have hR0 : 0 ≤ T / unfoldingConstant α := div_nonneg hT hc.le
    have hmR : (m : ℝ) ≤ max (T / unfoldingConstant α) ((T / unfoldingConstant α) / α) := by
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      have : (m : ℝ) ^ 2 ≤ quadraticValue α m n := by
        dsimp [quadraticValue]
        nlinarith [hα.le, sq_nonneg (n : ℝ)]
      have : (m : ℝ) ≤ T / unfoldingConstant α := hm2.trans (this.trans hR)
      exact this.trans (le_max_left _ _)
    have hnR : (n : ℝ) ≤ max (T / unfoldingConstant α) ((T / unfoldingConstant α) / α) := by
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hαn : α * (n : ℝ) ^ 2 ≤ quadraticValue α m n := by
        dsimp [quadraticValue]
        nlinarith [sq_nonneg (m : ℝ)]
      have : (n : ℝ) ^ 2 ≤ (T / unfoldingConstant α) / α := by
        rw [le_div_iff₀ hα]
        nlinarith
      have : (n : ℝ) ≤ (T / unfoldingConstant α) / α := hn2.trans this
      exact this.trans (le_max_right _ _)
    have hmB : m ≤ coordBound α (max (T / unfoldingConstant α) 0) := by
      apply nat_le_coordBound
      simpa [max_eq_left hR0] using hmR
    have hnB : n ≤ coordBound α (max (T / unfoldingConstant α) 0) := by
      apply nat_le_coordBound
      simpa [max_eq_left hR0] using hnR
    simp [candidatePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hm, hn, hmB, hnB,
      hval]

@[category API, AMS 11]
lemma unfoldedCount_mono {α : ℝ} (hα : 0 < α) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    unfoldedCount α T₁ ≤ unfoldedCount α T₂ := by
  classical
  refine Finset.card_le_card ?_
  intro p hp
  have hp' := hp
  simp [candidatePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp'
  exact (mem_candidatePairs_iff hα hp'.1.1.1 hp'.1.2.1).2 (hp'.2.trans hT)

@[category API, AMS 11]
lemma unfoldedCount_eq_zero_of_lt_ground {α T : ℝ} (hα : 0 < α)
    (hT : T < unfoldingConstant α * (1 + α)) :
    unfoldedCount α T = 0 := by
  classical
  refine Finset.card_eq_zero.2 ?_
  ext p
  constructor
  · intro hp
    have hp' := hp
    simp [candidatePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp'
    have := unfoldedValue_ge_ground hα hp'.1.1.1 hp'.1.2.1
    linarith
  · intro hp
    simp at hp

@[category API, AMS 11]
lemma one_le_unfoldedCount_ground {α : ℝ} (hα : 0 < α) :
    1 ≤ unfoldedCount α (unfoldingConstant α * (1 + α)) := by
  classical
  have hmem : (1, 1) ∈ candidatePairs α (unfoldingConstant α * (1 + α)) :=
    (mem_candidatePairs_iff hα (by norm_num) (by norm_num)).2 (by simp [unfoldedValue_ground])
  exact Finset.card_pos.2 ⟨(1, 1), hmem⟩

@[category API, AMS 11]
lemma threshold_nonempty {α : ℝ} (hα : 0 < α) (j : ℕ) :
    {T : ℝ | j + 1 ≤ unfoldedCount α T}.Nonempty := by
  classical
  let modes : Finset (ℕ × ℕ) := (Finset.Icc 1 (j + 1)).image fun m => (m, 1)
  have hcard : modes.card = j + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      simpa using congrArg Prod.fst h
  let T := modes.sup' (by
    refine ⟨(1, 1), ?_⟩
    simp [modes]) fun p => unfoldedValue α p.1 p.2
  refine ⟨T, ?_⟩
  have hsub : modes ⊆ candidatePairs α T := by
    intro p hp
    have hpI : p.1 ∈ Finset.Icc 1 (j + 1) ∧ p.2 = 1 := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨hm, rfl⟩
    have hm : 1 ≤ p.1 := (Finset.mem_Icc.1 hpI.1).1
    have hn : 1 ≤ p.2 := by simp [hpI.2]
    refine (mem_candidatePairs_iff hα hm hn).2 ?_
    exact Finset.le_sup' (fun p => unfoldedValue α p.1 p.2) hp
  have : modes.card ≤ unfoldedCount α T := Finset.card_le_card hsub
  simpa [hcard] using this

@[category API, AMS 11]
lemma threshold_bddBelow {α : ℝ} (hα : 0 < α) (j : ℕ) :
    BddBelow {T : ℝ | j + 1 ≤ unfoldedCount α T} := by
  refine ⟨0, ?_⟩
  intro T hT
  by_contra hneg
  have hT0 : T < unfoldingConstant α * (1 + α) := by
    have hc := unfoldingConstant_pos hα
    have : 0 < unfoldingConstant α * (1 + α) := mul_pos hc (by linarith [hα.le])
    linarith
  have : unfoldedCount α T = 0 := unfoldedCount_eq_zero_of_lt_ground hα hT0
  simp [this] at hT

@[category API, AMS 11]
lemma threshold_subset {α : ℝ} (_hα : 0 < α) {j k : ℕ} (hjk : j ≤ k) :
    {T : ℝ | k + 1 ≤ unfoldedCount α T} ⊆ {T : ℝ | j + 1 ≤ unfoldedCount α T} := by
  intro T hT
  exact (Nat.succ_le_succ hjk).trans hT

/-- For $\alpha > 0$, the unfolded eigenvalues are nondecreasing. -/
@[category test, AMS 11]
theorem unfoldedEigenvalue_mono {α : ℝ} (hα : 0 < α) {j k : ℕ} (hjk : j ≤ k) :
    unfoldedEigenvalue α j ≤ unfoldedEigenvalue α k :=
  csInf_le_csInf (threshold_bddBelow hα j) (threshold_nonempty hα k) (threshold_subset hα hjk)

/-- The first unfolded eigenvalue is the ground state $(m,n) = (1,1)$. -/
@[category test, AMS 11]
theorem unfoldedEigenvalue_zero {α : ℝ} (hα : 0 < α) :
    unfoldedEigenvalue α 0 = unfoldingConstant α * (1 + α) := by
  let g := unfoldingConstant α * (1 + α)
  have hset : {T : ℝ | 1 ≤ unfoldedCount α T} = Set.Ici g := by
    ext T
    constructor
    · intro hT
      by_contra hlt
      have : unfoldedCount α T = 0 :=
        unfoldedCount_eq_zero_of_lt_ground hα (lt_of_not_ge hlt)
      simp [this] at hT
    · intro hT
      have hmono := unfoldedCount_mono hα hT
      exact (one_le_unfoldedCount_ground hα).trans hmono
  rw [unfoldedEigenvalue, hset, csInf_Ici]

/-- The spacing distribution is nonnegative. -/
@[category test, AMS 11]
theorem levelSpacingCDF_nonneg (α : ℝ) (N : ℕ) (s : ℝ) :
    0 ≤ levelSpacingCDF α N s := by
  classical
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The spacing distribution is at most $1$. -/
@[category test, AMS 11]
theorem levelSpacingCDF_le_one (α : ℝ) (N : ℕ) (s : ℝ) :
    levelSpacingCDF α N s ≤ 1 := by
  classical
  by_cases hN : N = 0
  · simp [levelSpacingCDF, hN]
  · have hcard :
        ((Finset.range N).filter fun j =>
          unfoldedEigenvalue α (j + 1) - unfoldedEigenvalue α j ≤ s).card ≤ N := by
      simpa using Finset.card_filter_le (Finset.range N) _
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [levelSpacingCDF, div_le_one hNpos]
    exact_mod_cast hcard

/-- The spacing distribution is nondecreasing in the gap threshold. -/
@[category test, AMS 11]
theorem levelSpacingCDF_mono (α : ℝ) (N : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    levelSpacingCDF α N s₁ ≤ levelSpacingCDF α N s₂ := by
  classical
  have hsub :
      ((Finset.range N).filter fun j =>
          unfoldedEigenvalue α (j + 1) - unfoldedEigenvalue α j ≤ s₁) ⊆
        ((Finset.range N).filter fun j =>
          unfoldedEigenvalue α (j + 1) - unfoldedEigenvalue α j ≤ s₂) := by
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans hs⟩
  have hcard := Finset.card_le_card hsub
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- **Berry–Tabor level-spacing conjecture for rectangular billiards.**
For Lebesgue-almost every $\alpha > 0$, the nearest-neighbour spacing distribution of the
unfolded rectangular spectrum converges to the exponential law:
$$\lim_{N\to\infty} F_\alpha(N,s) = 1 - e^{-s} \qquad (s \ge 0).$$ -/
@[category research open, AMS 11 81]
theorem berry_tabor_level_spacing_conjecture :
    ∀ᵐ α ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ s : ℝ, 0 ≤ s →
        Tendsto (fun N : ℕ => levelSpacingCDF α N s) atTop (𝓝 (1 - Real.exp (-s))) := by
  sorry

end BerryTaborLevelSpacing
