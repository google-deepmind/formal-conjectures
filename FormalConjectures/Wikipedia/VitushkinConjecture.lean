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
# Vitushkin's conjecture

## Mathematical problem

For a compact set $K \subseteq \mathbb{C}$, the *analytic capacity* of $K$ is
$$\gamma(K) = \sup \{ |f'(\infty)| \},$$
where the supremum runs over all functions $f$ holomorphic on $\mathbb{C} \setminus K$ with
$|f| \le 1$ there and $f(\infty) = 0$, and where
$f'(\infty) = \lim_{z \to \infty} z \, (f(z) - f(\infty))$.
By a theorem of Ahlfors, $\gamma(K) = 0$ if and only if $K$ is *removable for bounded analytic
functions*, i.e. every bounded holomorphic function on $\mathbb{C} \setminus K$ is constant.
Painlevé's problem asks for a geometric characterization of such sets.

The *Favard length* of $K$ is the average length of its orthogonal projections onto lines:
$$\operatorname{Fav}(K) = \int_0^{\pi} \mathcal{L}^1(p_\theta(K)) \, d\theta, \qquad
p_\theta(z) = \operatorname{Re} z \cos\theta + \operatorname{Im} z \sin\theta .$$

**Vitushkin's conjecture.** A compact set $K \subseteq \mathbb{C}$ has $\gamma(K) = 0$ if and only
if $\operatorname{Fav}(K) = 0$.

For sets with $\mathcal{H}^1(K) < \infty$, the Besicovitch–Federer projection theorem shows that
$\operatorname{Fav}(K) = 0$ if and only if $K$ is *purely unrectifiable*, i.e. $K$ meets every
rectifiable curve in a set of zero length.

## Status

- *Finite length: solved (true).* Mattila, Melnikov and Verdera (1996) proved the conjecture for
  Ahlfors–David regular sets, and David (1998) proved it for all compact sets with
  $\mathcal{H}^1(K) < \infty$: such a set is removable if and only if it is purely
  unrectifiable. The converse direction for rectifiable pieces goes back to Calderón's theorem on
  the Cauchy integral on Lipschitz graphs.
- *$\sigma$-finite length: solved (true).* Tolsa's semiadditivity of analytic capacity (2003)
  combined with David's theorem gives the conjecture when $K$ has $\sigma$-finite length.
- *Hausdorff dimension $\neq 1$: solved (true).* If $\dim_H K < 1$ both quantities vanish; if
  $\dim_H K > 1$ both are positive.
- *General compact sets: disproved.* Mattila (1986) showed that the conjecture fails in general
  (vanishing of Favard length is not invariant under conformal maps, while vanishing of analytic
  capacity is), and Jones and Murai (1988) constructed a compact set with
  $\operatorname{Fav}(K) = 0$ but $\gamma(K) > 0$.
- *Open direction.* It is still open whether $\operatorname{Fav}(K) > 0$ implies $\gamma(K) > 0$
  for every compact $K$ (Chang–Tolsa 2020 and Dąbrowski–Villa 2022 give partial results).

## Formalization notes

- Since `f` is only constrained on $\mathbb{C} \setminus K$, which is a neighbourhood of $\infty$
  for compact $K$, the conditions $f(\infty) = 0$ and $f'(\infty) = c$ are encoded by the single
  limit $z f(z) \to c$ along `Filter.cocompact ℂ`; this limit forces $f(z) \to 0$.
- `analyticCapacity` takes values in `ℝ≥0∞`; only the question whether it vanishes matters here.
- A rectifiable curve is represented as a Lipschitz image of `[0, 1]`.
- The Favard length is not normalized by $1/\pi$, which does not affect whether it vanishes.

*References:*
- [Wikipedia: Analytic capacity](https://en.wikipedia.org/wiki/Analytic_capacity)
- Formal Conjectures issue
  [#3481](https://github.com/google-deepmind/formal-conjectures/issues/3481)
- X. Tolsa, *Analytic capacity, the Cauchy transform, and non-homogeneous Calderón–Zygmund
  theory*, Progress in Mathematics 307, Birkhäuser (2014),
  [doi:10.1007/978-3-319-00596-6](https://doi.org/10.1007/978-3-319-00596-6).
- J. Garnett, *Analytic capacity and measure*, Lecture Notes in Math. 297, Springer (1972).
- L. Ahlfors, *Bounded analytic functions*, Duke Math. J. 14 (1947), 1–11.
- P. Mattila, *Smooth maps, null-sets for integralgeometric measure and analytic capacity*,
  Ann. of Math. 123 (1986), 303–309.
- P. W. Jones and T. Murai, *Positive analytic capacity but zero Buffon needle probability*,
  Pacific J. Math. 133 (1988), 99–114.
- P. Mattila, M. S. Melnikov and J. Verdera, *The Cauchy integral, analytic capacity, and
  uniform rectifiability*, Ann. of Math. 144 (1996), 127–136.
- G. David, *Unrectifiable 1-sets have vanishing analytic capacity*, Rev. Mat. Iberoam. 14
  (1998), 369–479.
- X. Tolsa, *Painlevé's problem and the semiadditivity of analytic capacity*, Acta Math. 190
  (2003), 105–149.
- A. Chang and X. Tolsa, *Analytic capacity and projections*, J. Eur. Math. Soc. 22 (2020),
  4121–4159, [arXiv:1712.00594](https://arxiv.org/abs/1712.00594).
- D. Dąbrowski and M. Villa, *Analytic capacity and dimension of sets with plenty of big
  projections*, [arXiv:2204.05804](https://arxiv.org/abs/2204.05804).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace VitushkinConjecture

/-- A pair `(f, c)` is *admissible* for `K` if `f` is holomorphic on $\mathbb{C} \setminus K$,
bounded by `1` there, and $z f(z) \to c$ as $z \to \infty$. For compact `K` this says that
`f` extends holomorphically to $\infty$ with $f(\infty) = 0$ and $f'(\infty) = c$. -/
def IsAdmissible (K : Set ℂ) (f : ℂ → ℂ) (c : ℂ) : Prop :=
  DifferentiableOn ℂ f Kᶜ ∧ (∀ z ∈ Kᶜ, ‖f z‖ ≤ 1) ∧
    Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 c)

/-- The analytic capacity $\gamma(K) = \sup |f'(\infty)|$ over admissible functions. -/
noncomputable def analyticCapacity (K : Set ℂ) : ℝ≥0∞ :=
  ⨆ (f : ℂ → ℂ) (c : ℂ) (_ : IsAdmissible K f c), (‖c‖₊ : ℝ≥0∞)

/-- `K` is removable for bounded analytic functions if every bounded holomorphic function on
$\mathbb{C} \setminus K$ is constant there. -/
def IsRemovable (K : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Kᶜ → (∃ M : ℝ, ∀ z ∈ Kᶜ, ‖f z‖ ≤ M) →
    ∃ a : ℂ, ∀ z ∈ Kᶜ, f z = a

/-- Orthogonal projection of the plane onto the line through `0` in direction `θ`. -/
noncomputable def proj (θ : ℝ) (z : ℂ) : ℝ :=
  z.re * Real.cos θ + z.im * Real.sin θ

/-- The Favard length $\int_0^{\pi} \mathcal{L}^1(p_\theta(K)) \, d\theta$. -/
noncomputable def favardLength (K : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ θ in Set.Icc 0 Real.pi, volume (proj θ '' K)

/-- `K` is purely unrectifiable if it meets every rectifiable curve (a Lipschitz image of
`[0, 1]`) in a set of zero one-dimensional Hausdorff measure. -/
def IsPurelyUnrectifiable (K : Set ℂ) : Prop :=
  ∀ (L : ℝ≥0) (g : ℝ → ℂ), LipschitzWith L g → μH[1] (K ∩ g '' Set.Icc 0 1) = 0

/-! ### Basic API -/

/-- Admissibility is monotone in the compact set. -/
@[category API, AMS 30]
theorem IsAdmissible.mono {K L : Set ℂ} (hKL : K ⊆ L) {f : ℂ → ℂ} {c : ℂ}
    (h : IsAdmissible K f c) : IsAdmissible L f c :=
  ⟨h.1.mono (Set.compl_subset_compl.mpr hKL),
    fun z hz => h.2.1 z (Set.compl_subset_compl.mpr hKL hz), h.2.2⟩

/-- Analytic capacity is monotone. -/
@[category API, AMS 30]
theorem analyticCapacity_mono {K L : Set ℂ} (hKL : K ⊆ L) :
    analyticCapacity K ≤ analyticCapacity L :=
  iSup₂_mono fun _f _c => iSup_mono' fun h => ⟨h.mono hKL, le_rfl⟩

/-- Favard length is monotone. -/
@[category API, AMS 28]
theorem favardLength_mono {K L : Set ℂ} (hKL : K ⊆ L) :
    favardLength K ≤ favardLength L :=
  lintegral_mono fun _ => measure_mono (Set.image_mono hKL)

/-- Pure unrectifiability passes to subsets. -/
@[category API, AMS 28]
theorem IsPurelyUnrectifiable.anti {K L : Set ℂ} (hKL : K ⊆ L)
    (h : IsPurelyUnrectifiable L) : IsPurelyUnrectifiable K :=
  fun M g hg => measure_mono_null (Set.inter_subset_inter_left _ hKL) (h M g hg)

/-- An admissible function for the empty set is a bounded entire function, hence constant by
Liouville's theorem; the normalization at $\infty$ forces $f'(\infty) = 0$. -/
@[category API, AMS 30]
theorem IsAdmissible.eq_zero_of_empty {f : ℂ → ℂ} {c : ℂ} (h : IsAdmissible ∅ f c) :
    c = 0 := by
  obtain ⟨hd, hb, ht⟩ := h
  rw [Set.compl_empty, differentiableOn_univ] at hd
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨1, by rintro _ ⟨z, rfl⟩; exact hb z fun h => h⟩
  have hconst : ∀ z, f z = f 0 := fun z => hd.apply_eq_apply_of_bounded hbdd z 0
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hprod : Tendsto (fun z : ℂ => z⁻¹ * (z * f z)) (cocompact ℂ) (𝓝 (0 * c)) :=
    hinv.mul ht
  rw [zero_mul] at hprod
  have hev : (fun z : ℂ => z⁻¹ * (z * f z)) =ᶠ[cocompact ℂ] fun _ => f 0 := by
    have hne : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    filter_upwards [hne] with z hz
    rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul, hconst z]
  have hf0 : f 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := f 0)) (hprod.congr' hev)
  have hzero : (fun z : ℂ => z * f z) = fun _ => 0 := by
    funext z
    rw [hconst z, hf0, mul_zero]
  rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-! ### Sanity checks -/

/-- The empty set has zero analytic capacity. -/
@[category test, AMS 30]
theorem analyticCapacity_empty : analyticCapacity ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  refine iSup_le fun f => iSup_le fun c => iSup_le fun h => ?_
  rw [h.eq_zero_of_empty, nnnorm_zero, ENNReal.coe_zero]

/-- The empty set is removable (Liouville's theorem). -/
@[category test, AMS 30]
theorem isRemovable_empty : IsRemovable ∅ := by
  intro f hd ⟨M, hM⟩
  rw [Set.compl_empty, differentiableOn_univ] at hd
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z fun h => h⟩
  exact ⟨f 0, fun z _ => hd.apply_eq_apply_of_bounded hbdd z 0⟩

/-- The empty set has zero Favard length. -/
@[category test, AMS 28]
theorem favardLength_empty : favardLength ∅ = 0 := by
  simp only [favardLength, Set.image_empty, measure_empty, lintegral_zero]

/-- The empty set is purely unrectifiable. -/
@[category test, AMS 28]
theorem isPurelyUnrectifiable_empty : IsPurelyUnrectifiable ∅ := by
  intro L g _
  rw [Set.empty_inter, measure_empty]

/-- The projection in direction `0` is the real part. -/
@[category test, AMS 28]
theorem proj_zero (z : ℂ) : proj 0 z = z.re := by
  rw [proj, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]

/-! ### Main statements -/

/-- **Ahlfors' theorem.** A compact set has zero analytic capacity if and only if it is
removable for bounded analytic functions. -/
@[category research solved, AMS 30]
theorem analyticCapacity_eq_zero_iff_isRemovable (K : Set ℂ) (hK : IsCompact K) :
    analyticCapacity K = 0 ↔ IsRemovable K := by
  sorry

/-- **Vitushkin's conjecture for sets of finite length** (David 1998, building on
Mattila–Melnikov–Verdera 1996 and Calderón). If $\mathcal{H}^1(K) < \infty$, then
$\gamma(K) = 0$ if and only if `K` is purely unrectifiable. -/
@[category research solved, AMS 28 30 42]
theorem vitushkin_finite_length (K : Set ℂ) (hK : IsCompact K) (hH : μH[1] K < ∞) :
    analyticCapacity K = 0 ↔ IsPurelyUnrectifiable K := by
  sorry

/-- **Vitushkin's conjecture for sets of finite length, Favard length form.** If
$\mathcal{H}^1(K) < \infty$, then $\gamma(K) = 0$ if and only if $\operatorname{Fav}(K) = 0$
(David 1998 together with the Besicovitch–Federer projection theorem). -/
@[category research solved, AMS 28 30 42]
theorem vitushkin_finite_length_favard (K : Set ℂ) (hK : IsCompact K) (hH : μH[1] K < ∞) :
    analyticCapacity K = 0 ↔ favardLength K = 0 := by
  sorry

/-- **Vitushkin's conjecture for sets of $\sigma$-finite length** (Tolsa 2003 together with
David 1998). -/
@[category research solved, AMS 28 30 42]
theorem vitushkin_sigma_finite (K : Set ℂ) (hK : IsCompact K) (s : ℕ → Set ℂ)
    (hs : ∀ n, μH[1] (s n) < ∞) (hKs : K ⊆ ⋃ n, s n) :
    analyticCapacity K = 0 ↔ IsPurelyUnrectifiable K := by
  sorry

/-- **Vitushkin's conjecture away from dimension one.** If $\dim_H K \neq 1$, then
$\gamma(K) = 0$ if and only if $\operatorname{Fav}(K) = 0$. -/
@[category research solved, AMS 28 30]
theorem vitushkin_dimH_ne_one (K : Set ℂ) (hK : IsCompact K) (hdim : dimH K ≠ 1) :
    analyticCapacity K = 0 ↔ favardLength K = 0 := by
  sorry

/-- **Vitushkin's conjecture is false in general** (Mattila 1986, Jones–Murai 1988): it is not
true that every compact set has zero analytic capacity exactly when it has zero Favard length. -/
@[category research solved, AMS 28 30]
theorem vitushkin_conjecture :
    ¬ ∀ K : Set ℂ, IsCompact K → (analyticCapacity K = 0 ↔ favardLength K = 0) := by
  sorry

/-- **Jones–Murai (1988).** There is a compact set with zero Favard length and positive analytic
capacity. -/
@[category research solved, AMS 28 30]
theorem jones_murai :
    ∃ K : Set ℂ, IsCompact K ∧ favardLength K = 0 ∧ 0 < analyticCapacity K := by
  sorry

/-- **The remaining direction of Vitushkin's conjecture (open).** Every compact set with positive
Favard length has positive analytic capacity. -/
@[category research open, AMS 28 30]
theorem vitushkin_positive_favardLength (K : Set ℂ) (hK : IsCompact K)
    (hFav : 0 < favardLength K) : 0 < analyticCapacity K := by
  sorry

end VitushkinConjecture
