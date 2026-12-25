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
# Erdős Problem 1070

*References:*
- [erdosproblems.com/1070](https://www.erdosproblems.com/1070)
- [DuVa26] Dúcz, Á. and Varga, D., *A unit-distance graph in the plane with independence ratio
  below 1/4*. [arXiv:2606.28157](https://arxiv.org/abs/2606.28157) (2026).
- [Er87b] Erdős, P., *Some combinatorial and metric problems in geometry*.
  Intuitive geometry (Siófok, 1985) (1987), 167-177.
  [PDF](https://www.renyi.hu/~p_erdos/1987-27.pdf)
- [MRVZ23] Matolcsi, M., Ruzsa, I. Z., Varga, D. and Zsámboki, P., *The fractional chromatic
  number of the plane is at least $4$*. [arXiv:2311.10069](https://arxiv.org/abs/2311.10069)
  (2023).

If we also insist that no two points are distance $<1$ apart, we get
[erdosproblems.com/1066](https://www.erdosproblems.com/1066).
-/

@[expose] public section

open Filter SimpleGraph
open scoped EuclideanGeometry Topology

namespace Erdos1070

/-- $f(n)$: the largest $m$ such that, for every set $X$ of $n$ distinct points of
$\mathbb{R}^2$, the graph on $X$ joining points at distance exactly $1$ has an independent set
with at least $m$ vertices. In other words, $X$ contains $m$ points, no two of which are at
distance $1$. The set of such $m$ contains $0$ and is bounded by $n$, so `sSup` is a true
maximum. For $n = 0$ the value is $0$. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset ℝ², X.card = n →
    m ≤ (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum}

/-- For every finite set `X` of points, $f(|X|)$ is at most the independence number of the unit
distance graph on `X`. -/
@[category API, AMS 5 52]
theorem f_le (X : Finset ℝ²) :
    f X.card ≤ (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum := by
  refine csSup_le ⟨0, fun _ _ => Nat.zero_le _⟩ ?_
  intro m hm
  exact hm X rfl

def erdos_1070.parts.i.answer : ℝ := sorry

/--
Let $f(n)$ be maximal such that, given any $n$ points in $\mathbb{R}^2$, there exist $f(n)$ points
such that no two are distance $1$ apart. Estimate $f(n)$. In particular, is it true that
$f(n)\geq n/4$?

This is the first part, a problem of Erdős [Er87b, p. 171]. Since $f(n)=\Theta(n)$ is already
known, we ask for $\lim f(n)/n$. The limit exists by Fekete's lemma, since placing two
configurations far apart shows $f(a+b) \leq f(a)+f(b)$.
-/
@[category research open, question value, AMS 5 52]
theorem erdos_1070.parts.i :
    Tendsto (fun n : ℕ ↦ (f n : ℝ) / n) atTop (𝓝 erdos_1070.parts.i.answer) := by
  sorry

/--
Let $f(n)$ be maximal such that, given any $n$ points in $\mathbb{R}^2$, there exist $f(n)$ points
such that no two are distance $1$ apart. Estimate $f(n)$. In particular, is it true that
$f(n)\geq n/4$?

This is the second part, read as the inequality for every $n$. The answer is no: Dúcz and Varga
[DuVa26, Theorem 1] construct a finite unit distance graph $G$ in the plane with
$\alpha(G) < |V(G)|/4$. For its vertex set $X$, `f_le X` gives
$f(|X|) \leq \alpha(U_X) \leq \alpha(G) < |X|/4$, where $U_X$ is the unit distance graph on $X$.
-/
@[category research solved, question, AMS 5 52]
theorem erdos_1070.parts.ii : ¬ ∀ n : ℕ, (n : ℝ) / 4 ≤ (f n : ℝ) := by
  sorry

/--
The Moser spindle shows $f(n)\leq \frac{2}{7}n\approx 0.285n$.

The Moser spindle has $7$ points and independence number $2$, so $m$ far-apart copies give the
bound for $n=7m$.
-/
@[category textbook, AMS 5 52]
theorem erdos_1070.variants.moser_spindle (m : ℕ) : f (7 * m) ≤ 2 * m := by
  let r11 : ℝ := Real.sqrt 11
  let r3 : ℝ := Real.sqrt 3
  have hr11_sq : r11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hr3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_pos : 0 < r3 := Real.sqrt_pos.mpr (by norm_num)
  have hr11_gt3 : 3 < r11 := by
    have : (3 : ℝ) ^ 2 < r11 ^ 2 := by rw [hr11_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 11]
  have hr11_lt4 : r11 < 4 := by
    have : r11 ^ 2 < (4 : ℝ) ^ 2 := by rw [hr11_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 11]
  have hr3_gt1 : 1 < r3 := by
    have : (1 : ℝ) ^ 2 < r3 ^ 2 := by rw [hr3_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hr3_lt2 : r3 < 2 := by
    have : r3 ^ 2 < (2 : ℝ) ^ 2 := by rw [hr3_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  let M : Fin 7 → ℝ² := ![
    !₂[0, 0],
    !₂[r11 / 4 - 1 / (4 * r3), 1 / 4 + r11 / (4 * r3)],
    !₂[r11 / 4 + 1 / (4 * r3), 1 / 4 - r11 / (4 * r3)],
    !₂[r11 / 2, 1 / 2],
    !₂[r11 / 4 - 1 / (4 * r3), -(1 / 4 + r11 / (4 * r3))],
    !₂[r11 / 4 + 1 / (4 * r3), -(1 / 4 - r11 / (4 * r3))],
    !₂[r11 / 2, -(1 / 2)]
  ]
  have hM_x_nonneg : ∀ j : Fin 7, 0 ≤ (M j).ofLp 0 := by
    intro j
    fin_cases j <;> dsimp [M]
    · norm_num
    · have : 1 / (4 * r3) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · positivity
    · positivity
    · have : 1 / (4 * r3) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · positivity
    · positivity
  have hM_x_lt2 : ∀ j : Fin 7, (M j).ofLp 0 < 2 := by
    intro j
    fin_cases j <;> dsimp [M]
    · norm_num
    · have : 0 < 1 / (4 * r3) := by positivity
      linarith
    · have : 1 / (4 * r3) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · linarith
    · have : 0 < 1 / (4 * r3) := by positivity
      linarith
    · have : 1 / (4 * r3) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · linarith
  have hM_inj : Function.Injective M := by
    have h14 : 0 < 1 / 4 + r11 / (4 * r3) := by positivity
    have h25 : 1 / 4 - r11 / (4 * r3) < 0 := by
      have : 1 / 4 < r11 / (4 * r3) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hx01 : (0 : ℝ) < r11 / 4 - 1 / (4 * r3) := by
      have : 1 / (4 * r3) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hx12 : r11 / 4 - 1 / (4 * r3) < r11 / 4 + 1 / (4 * r3) := by
      have : 0 < 1 / (4 * r3) := by positivity
      linarith
    have hx23 : r11 / 4 + 1 / (4 * r3) < r11 / 2 := by
      have : 1 / (4 * r3) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hne_01 : (0 : ℝ) ≠ r11 / 4 - 1 / (4 * r3) := hx01.ne
    have hne_02 : (0 : ℝ) ≠ r11 / 4 + 1 / (4 * r3) := (hx01.trans hx12).ne
    have hne_03 : (0 : ℝ) ≠ r11 / 2 := (hx01.trans (hx12.trans hx23)).ne
    have hne_12 : r11 / 4 - 1 / (4 * r3) ≠ r11 / 4 + 1 / (4 * r3) := hx12.ne
    have hne_13 : r11 / 4 - 1 / (4 * r3) ≠ r11 / 2 := (hx12.trans hx23).ne
    have hne_23 : r11 / 4 + 1 / (4 * r3) ≠ r11 / 2 := hx23.ne
    have hne_y14 : (1 / 4 + r11 / (4 * r3) : ℝ) ≠ -(1 / 4 + r11 / (4 * r3)) := by linarith
    have hne_y25 : (1 / 4 - r11 / (4 * r3) : ℝ) ≠ -(1 / 4 - r11 / (4 * r3)) := by linarith
    have hne_y36 : (1 / 2 : ℝ) ≠ -(1 / 2) := by norm_num
    intro a b hab
    have hx : (M a).ofLp 0 = (M b).ofLp 0 := congr_fun (congr_arg WithLp.ofLp hab) 0
    have hy : (M a).ofLp 1 = (M b).ofLp 1 := congr_fun (congr_arg WithLp.ofLp hab) 1
    fin_cases a <;> fin_cases b <;> dsimp [M] at hx hy <;>
      first | rfl | exact False.elim (hne_01 hx) | exact False.elim (hne_01 hx.symm)
            | exact False.elim (hne_02 hx) | exact False.elim (hne_02 hx.symm)
            | exact False.elim (hne_03 hx) | exact False.elim (hne_03 hx.symm)
            | exact False.elim (hne_12 hx) | exact False.elim (hne_12 hx.symm)
            | exact False.elim (hne_13 hx) | exact False.elim (hne_13 hx.symm)
            | exact False.elim (hne_23 hx) | exact False.elim (hne_23 hx.symm)
            | exact False.elim (hne_y14 hy) | exact False.elim (hne_y14 hy.symm)
            | exact False.elim (hne_y25 hy) | exact False.elim (hne_y25 hy.symm)
            | exact False.elim (hne_y36 hy) | exact False.elim (hne_y36 hy.symm)
  let pt : Fin m × Fin 7 → ℝ² := fun p => M p.2 + !₂[(10 * (p.1 : ℕ) : ℝ), 0]
  have hpt_inj : Function.Injective pt := by
    intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
    have hx : (M j₁).ofLp 0 + 10 * (k₁ : ℝ) = (M j₂).ofLp 0 + 10 * (k₂ : ℝ) := by
      simpa [pt] using congr_fun (congr_arg WithLp.ofLp h) 0
    have hk : k₁ = k₂ := by
      apply Fin.ext
      by_contra hne
      have h0₁ := hM_x_nonneg j₁
      have h2₁ := hM_x_lt2 j₁
      have h0₂ := hM_x_nonneg j₂
      have h2₂ := hM_x_lt2 j₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k₁ : ℕ) : ℝ) + 1 ≤ (k₂ : ℕ) := by exact_mod_cast hlt
        linarith
      · have : ((k₂ : ℕ) : ℝ) + 1 ≤ (k₁ : ℕ) := by exact_mod_cast hgt
        linarith
    subst hk
    have hM : M j₁ = M j₂ := by
      simpa [pt] using h
    exact Prod.ext rfl (hM_inj hM)
  have hdist_eq : ∀ (k : Fin m) (a b : Fin 7), dist (pt (k, a)) (pt (k, b)) = dist (M a) (M b) := by
    intro k a b
    simp [pt]
  have hdist_one : ∀ (a b : Fin 7),
      ((M a).ofLp 0 - (M b).ofLp 0) ^ 2 + ((M a).ofLp 1 - (M b).ofLp 1) ^ 2 = 1 →
      dist (M a) (M b) = 1 := by
    intro a b hsq
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    rw [hsq, Real.sqrt_one]
  have hr3_ne : r3 ≠ 0 := hr3_pos.ne'
  have hd01 : dist (M 0) (M 1) = 1 := hdist_one 0 1 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd02 : dist (M 0) (M 2) = 1 := hdist_one 0 2 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd12 : dist (M 1) (M 2) = 1 := hdist_one 1 2 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd13 : dist (M 1) (M 3) = 1 := hdist_one 1 3 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd23 : dist (M 2) (M 3) = 1 := hdist_one 2 3 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd04 : dist (M 0) (M 4) = 1 := hdist_one 0 4 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd05 : dist (M 0) (M 5) = 1 := hdist_one 0 5 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd45 : dist (M 4) (M 5) = 1 := hdist_one 4 5 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd46 : dist (M 4) (M 6) = 1 := hdist_one 4 6 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd56 : dist (M 5) (M 6) = 1 := hdist_one 5 6 (by dsimp [M]; field_simp; ring_nf; rw [hr11_sq, hr3_sq]; norm_num)
  have hd36 : dist (M 3) (M 6) = 1 := hdist_one 3 6 (by dsimp [M]; ring)
  let X : Finset ℝ² := Finset.univ.image pt
  have hX_card : X.card = 7 * m := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [← hX_card]
  refine (f_le X).trans ?_
  classical
  refine csSup_le ⟨0, ⟨∅, ⟨by simp [SimpleGraph.IsIndepSet], by simp⟩⟩⟩ ?_
  rintro n ⟨S, hS_indep, hS_card⟩
  have hblock : ∀ k : Fin m,
      (Finset.univ.filter fun j : Fin 7 =>
        ∃ hmem : pt (k, j) ∈ (X : Set ℝ²), (⟨pt (k, j), hmem⟩ : (X : Set ℝ²)) ∈ S).card ≤ 2 := by
    intro k
    let B : Finset (Fin 7) := Finset.univ.filter fun j : Fin 7 =>
      ∃ hmem : pt (k, j) ∈ (X : Set ℝ²), (⟨pt (k, j), hmem⟩ : (X : Set ℝ²)) ∈ S
    have hno : ∀ a b : Fin 7, dist (M a) (M b) = 1 → a ∈ B → b ∈ B → False := by
      intro a b hab ha hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨ha_mem, haS⟩ := ha
      obtain ⟨hb_mem, hbS⟩ := hb
      have hne : (⟨pt (k, a), ha_mem⟩ : (X : Set ℝ²)) ≠ ⟨pt (k, b), hb_mem⟩ := by
        intro heq
        have hpt_eq : pt (k, a) = pt (k, b) := congr_arg Subtype.val heq
        have hM_eq : M a = M b := by simpa [pt] using hpt_eq
        rw [hM_eq, _root_.dist_self] at hab
        norm_num at hab
      have hadj : (UnitDistancePlaneGraph (X : Set ℝ²)).Adj ⟨pt (k, a), ha_mem⟩ ⟨pt (k, b), hb_mem⟩ := by
        show dist (pt (k, a)) (pt (k, b)) = 1
        rw [hdist_eq, hab]
      exact hS_indep haS hbS hne hadj
    have htri1 : (B ∩ {1, 2, 3}).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl | rfl <;> rcases hb.2 with rfl | rfl | rfl
      · rfl
      · exact False.elim (hno 1 2 hd12 ha.1 hb.1)
      · exact False.elim (hno 1 3 hd13 ha.1 hb.1)
      · exact False.elim (hno 1 2 hd12 hb.1 ha.1)
      · rfl
      · exact False.elim (hno 2 3 hd23 ha.1 hb.1)
      · exact False.elim (hno 1 3 hd13 hb.1 ha.1)
      · exact False.elim (hno 2 3 hd23 hb.1 ha.1)
      · rfl
    have htri2 : (B ∩ {4, 5, 6}).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl | rfl <;> rcases hb.2 with rfl | rfl | rfl
      · rfl
      · exact False.elim (hno 4 5 hd45 ha.1 hb.1)
      · exact False.elim (hno 4 6 hd46 ha.1 hb.1)
      · exact False.elim (hno 4 5 hd45 hb.1 ha.1)
      · rfl
      · exact False.elim (hno 5 6 hd56 ha.1 hb.1)
      · exact False.elim (hno 4 6 hd46 hb.1 ha.1)
      · exact False.elim (hno 5 6 hd56 hb.1 ha.1)
      · rfl
    by_cases h0 : (0 : Fin 7) ∈ B
    · have hsub : B ⊆ {0, 3, 6} := by
        intro j hj
        fin_cases j
        · simp
        · exact False.elim (hno 0 1 hd01 h0 hj)
        · exact False.elim (hno 0 2 hd02 h0 hj)
        · simp
        · exact False.elim (hno 0 4 hd04 h0 hj)
        · exact False.elim (hno 0 5 hd05 h0 hj)
        · simp
      have h36 : (B ∩ {3, 6}).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
        · rfl
        · exact False.elim (hno 3 6 hd36 ha.1 hb.1)
        · exact False.elim (hno 3 6 hd36 hb.1 ha.1)
        · rfl
      have hunion : B = (B ∩ {0}) ∪ (B ∩ {3, 6}) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hj
          have := hsub hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> tauto
        · rintro (⟨hj, -⟩ | ⟨hj, -⟩) <;> exact hj
      calc B.card = ((B ∩ {0}) ∪ (B ∩ {3, 6})).card := by rw [← hunion]
        _ ≤ (B ∩ {0}).card + (B ∩ {3, 6}).card := Finset.card_union_le _ _
        _ ≤ ({0} : Finset (Fin 7)).card + 1 := add_le_add (Finset.card_le_card Finset.inter_subset_right) h36
        _ = 2 := by norm_num
    · have hunion : B = (B ∩ {1, 2, 3}) ∪ (B ∩ {4, 5, 6}) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hj
          fin_cases j
          · exact False.elim (h0 hj)
          · left; exact ⟨hj, Or.inl rfl⟩
          · left; exact ⟨hj, Or.inr (Or.inl rfl)⟩
          · left; exact ⟨hj, Or.inr (Or.inr rfl)⟩
          · right; exact ⟨hj, Or.inl rfl⟩
          · right; exact ⟨hj, Or.inr (Or.inl rfl)⟩
          · right; exact ⟨hj, Or.inr (Or.inr rfl)⟩
        · rintro (⟨hj, -⟩ | ⟨hj, -⟩) <;> exact hj
      calc B.card = ((B ∩ {1, 2, 3}) ∪ (B ∩ {4, 5, 6})).card := by rw [← hunion]
        _ ≤ (B ∩ {1, 2, 3}).card + (B ∩ {4, 5, 6}).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add htri1 htri2
        _ = 2 := by norm_num
  have hS_le : S.card ≤ ∑ k : Fin m,
      (Finset.univ.filter fun j : Fin 7 =>
        ∃ hmem : pt (k, j) ∈ (X : Set ℝ²), (⟨pt (k, j), hmem⟩ : (X : Set ℝ²)) ∈ S).card := by
    let g : Fin m × Fin 7 → (X : Set ℝ²) := fun p => ⟨pt p, Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_univ p))⟩
    have hg_surj : ∀ x ∈ S, ∃ p : Fin m × Fin 7, g p = x := by
      intro ⟨v, hv⟩ _
      simp only [X, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨p, rfl⟩ := hv
      exact ⟨p, rfl⟩
    let T : Finset (Fin m × Fin 7) := Finset.univ.filter fun p => g p ∈ S
    have hS_sub : S ⊆ T.image g := by
      intro x hx
      obtain ⟨p, rfl⟩ := hg_surj x hx
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hx⟩, rfl⟩
    have hT_eq : T.card = ∑ k : Fin m,
        (Finset.univ.filter fun j : Fin 7 =>
          ∃ hmem : pt (k, j) ∈ (X : Set ℝ²), (⟨pt (k, j), hmem⟩ : (X : Set ℝ²)) ∈ S).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨k, j⟩ hp
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_univ (k, j))), hp⟩
      · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · rintro ⟨k, j⟩ hkj
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hkj
        obtain ⟨_, hmemS⟩ := hkj
        exact ⟨(k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemS⟩, rfl⟩
    calc S.card ≤ (T.image g).card := Finset.card_le_card hS_sub
      _ ≤ T.card := Finset.card_image_le
      _ = _ := hT_eq
  calc n = S.card := hS_card.symm
    _ ≤ ∑ k : Fin m,
        (Finset.univ.filter fun j : Fin 7 =>
          ∃ hmem : pt (k, j) ∈ (X : Set ℝ²), (⟨pt (k, j), hmem⟩ : (X : Set ℝ²)) ∈ S).card := hS_le
    _ ≤ ∑ _k : Fin m, 2 := Finset.sum_le_sum (fun k _ => hblock k)
    _ = 2 * m := by simp [mul_comm]

/--
Matolcsi, Ruzsa, Varga, and Zsámboki [MRVZ23, Section 3, after Theorem 2] showed that for every
$\varepsilon>0$ there is a finite unit distance graph $G\subseteq\mathbb{R}^2$ whose largest
independent set has size at most $(1/4+\varepsilon)|G|$.
-/
@[category research solved, AMS 5 52]
theorem erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki_graphs :
    ∀ ε > (0 : ℝ), ∃ X : Finset ℝ², X.Nonempty ∧
      ((UnitDistancePlaneGraph (X : Set ℝ²)).indepNum : ℝ) ≤ (1 / 4 + ε) * X.card := by
  sorry

/--
Matolcsi, Ruzsa, Varga, and Zsámboki [MRVZ23] have improved the upper bound to
$$f(n) \leq \left(\frac{1}{4}+o(1)\right)n.$$

This follows from the previous statement by taking disjoint copies of the graph far apart.
-/
@[category research solved, AMS 5 52]
theorem erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (1 / 4 + ε) * n := by
  sorry

end Erdos1070
