/-
Copyright 2027 The Formal Conjectures Authors.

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
# Wigner's crystallization conjecture for classical jellium in three dimensions

Jellium is a system of unit point charges that repel each other with the Coulomb potential
$1/|x-y|$ in a uniform background of opposite charge. Wigner [Wi34] predicted in 1934 that charges
without kinetic energy form a crystal. Fuchs [Fu35] computed in 1935 that the body-centred cubic
(BCC) lattice has less energy than other lattices.

Conjecture 35 of [Le22] says that the minimal energy per unit volume $e(s)$ of the Riesz gas with
potential $|x|^{-s}$ is attained by a Bravais lattice. Section IV.B of [Le22] adds that in
dimension $d = 3$ the optimal lattice is expected to be BCC for $0 < s \le 3/2$. This file treats
the Coulomb case $s = 1$, $d = 3$, where the conjecture reads
$e(1) = \zeta_{\mathrm{BCC}}(1) \approx -1.4442$.

*References:*
- [Le22] M. Lewin,
  [Coulomb and Riesz gases: The known and the unknown](https://arxiv.org/abs/2202.09240),
  J. Math. Phys. 63, 061101 (2022). Numbers below refer to version 2 on arXiv.
- [Wi34] E. Wigner,
  [On the interaction of electrons in metals](https://doi.org/10.1103/PhysRev.46.1002),
  Phys. Rev. 46, 1002–1011 (1934).
- [Fu35] K. Fuchs,
  [A quantum mechanical investigation of the cohesive forces of metallic
  copper](https://doi.org/10.1098/rspa.1935.0167), Proc. R. Soc. Lond. A 151, 585–602 (1935).
- [LN75] E. H. Lieb, H. Narnhofer,
  [The thermodynamic limit for jellium](https://doi.org/10.1007/BF01012066),
  J. Stat. Phys. 12, 291–310 (1975).
- [MN26] C. B. Muratov, M. Novaga,
  [BCC optimality for the three-dimensional Coulomb lattice energy](https://arxiv.org/abs/2610.29732),
  preprint (2026).
- [QCHL26] Z. Qiu, X. Cheng, H. Hao, J. Liu,
  [Body-centred cubic and face-centred cubic lattices as minimizers of the three-dimensional
  Epstein zeta function](https://arxiv.org/abs/2612.01679), preprint (2026).
- [LW26] S. Luo, J. Wei,
  [On BCC crystallization for three-point periodic Coulomb systems](https://arxiv.org/abs/2612.23538),
  preprint (2026).
- [Dr26] S. Drazsky, [Classical jellium has equilibrium configurations that are not
  BCC](https://github.com/sebastiandrazsky/physics-commons-solutions/tree/main/PC-4303),
  Lean proof (2026).
-/

@[expose] public section

open EuclideanGeometry Filter MeasureTheory Metric Set
open scoped ContDiff Laplacian Pointwise Real Topology

namespace Arxiv.«2202.09240»

/-! ## The energy per unit volume -/

/-- The jellium energy $\mathcal{E}_1(X, \Omega, \rho)$ of [Le22, (50)] for a finite set $X$ of
unit charges and a background of density $\rho$ in $\Omega$:
$$\sum_{\{x, y\} \subset X} \frac{1}{|x-y|} - \rho \sum_{x \in X} \int_\Omega \frac{dy}{|x-y|}
  + \frac{\rho^2}{2} \iint_{\Omega \times \Omega} \frac{dx\,dy}{|x-y|}.$$
The charges form a set, because two charges at the same point have infinite energy. The first sum
runs over ordered pairs and is therefore halved. -/
noncomputable def jelliumEnergy (X Ω : Set ℝ³) (ρ : ℝ) : ℝ :=
  (∑ᶠ p ∈ X.offDiag, 1 / dist p.1 p.2) / 2 - ρ * (∑ᶠ x ∈ X, ∫ y in Ω, 1 / dist x y) +
    ρ ^ 2 / 2 * (∫ x in Ω, ∫ y in Ω, 1 / dist x y)

/-- The minimal energy $E_1(N, \Omega, \rho)$ of $N$ charges in $\overline\Omega$ with a background
of density $\rho$ in $\Omega$, see [Le22, (51)]. -/
noncomputable def minEnergy (N : ℕ) (Ω : Set ℝ³) (ρ : ℝ) : ℝ :=
  sInf ((jelliumEnergy · Ω ρ) '' {X : Set ℝ³ | X.encard = N ∧ X ⊆ closure Ω})

/-- The open ball of volume $v$ centred at the origin. -/
noncomputable def ballOfVolume (v : ℝ) : Set ℝ³ := ball 0 ((3 * v / (4 * π)) ^ (1 / 3 : ℝ))

/-- The number $e$ is the minimal energy per unit volume $e(1)$ of jellium with density one. This is
the thermodynamic limit [Le22, (66)] for neutral systems: the minimal energy of $N$ charges in a
background of density one and volume $N$ is divided by the volume $N$. The limit exists [LN75] and
is the same for every smooth bounded shape of the background [Le22, Theorem 23]. We use balls. -/
def IsMinEnergyPerVolume (e : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ minEnergy N (ballOfVolume N) 1 / N) atTop (𝓝 e)

/-- The open Wigner–Seitz cell of a lattice $L$: the points that are closer to the origin than to
any other point of $L$. -/
def wignerSeitzCell (L : Submodule ℤ ℝ³) : Set ℝ³ := {x | ∀ z ∈ L, z ≠ 0 → ‖x‖ < dist x z}

/-- The number $e$ is the jellium energy per unit volume of the lattice $L$, for a lattice of
covolume one. This is the limit [Le22, (102)] with one charge per cell. Take the lattice points in a
ball of radius $R$ and, as the background, their Wigner–Seitz cells. Divide the energy by the volume
of the ball and let $R \to \infty$. Each cell is neutral and symmetric, so it has no dipole moment;
other fundamental domains can give other values.

By [Le22, Lemmas 31 and 32] the limit exists and equals $\zeta_L(1)$. Here $\zeta_L$ is the analytic
continuation of the Epstein zeta function
$\zeta_L(s) = \frac12 \sum_{z \in L \setminus \{0\}} |z|^{-s}$. -/
def IsLatticeEnergyPerVolume (L : Submodule ℤ ℝ³) (e : ℝ) : Prop :=
  Tendsto (fun R : ℝ ↦ jelliumEnergy (L ∩ ball 0 R) (⋃ z ∈ (L : Set ℝ³) ∩ ball 0 R,
    z +ᵥ wignerSeitzCell L) 1 / volume.real (ball (0 : ℝ³) R)) atTop (𝓝 e)

/-- The three-dimensional lattices with covolume one, that is, with one point per unit volume. -/
def unitLattices : Set (Submodule ℤ ℝ³) :=
  {L | ∃ _ : DiscreteTopology L, IsZLattice ℝ L ∧ ZLattice.covolume L = 1}

/-- The energies per unit volume of the lattices of covolume one: the numbers $\zeta_L(1)$ with
$|Q| = 1$ in [Le22, (107)]. -/
def latticeEnergies : Set ℝ := {e | ∃ L ∈ unitLattices, IsLatticeEnergyPerVolume L e}

/-- Primitive vectors of the BCC lattice with cubes of side $a = 2^{1/3}$: the vectors
$\frac a2 (-1, 1, 1)$, $\frac a2 (1, -1, 1)$ and $\frac a2 (1, 1, -1)$ from a corner of a cube to
three centres. -/
noncomputable def bccVector : Fin 3 → ℝ³ :=
  fun i ↦ (2 ^ (1 / 3 : ℝ) / 2 : ℝ) • (![!₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1]] i)

/-- The body-centred cubic lattice with one point per unit volume. -/
noncomputable def bcc : Submodule ℤ ℝ³ := Submodule.span ℤ (range bccVector)

/-! ## The conjectures -/

/-- **Wigner's conjecture** for classical jellium in three dimensions: the BCC lattice has the
minimal energy per unit volume, $e(1) = \zeta_{\mathrm{BCC}}(1)$. This is [Le22, Conjecture 35] for
$s = 1$ and $d = 3$, with the lattice named in [Le22, Section IV.B]. Among periodic configurations
with one or three charges per cell, the preprints [MN26] and [LW26] prove that BCC is optimal. -/
@[category research open, AMS 52 82]
theorem bcc_minimal_energy : ∃ e, IsMinEnergyPerVolume e ∧ IsLatticeEnergyPerVolume bcc e := by
  sorry

/-- [Le22, Conjecture 35] for $s = 1$ and $d = 3$, without naming the lattice: the minimal energy
per unit volume of jellium is the minimum of $\zeta_L(1)$ over all lattices $L$ of covolume one. -/
@[category research open, AMS 52 82]
theorem bcc_minimal_energy.variants.some_lattice :
    ∃ e, IsMinEnergyPerVolume e ∧ IsLeast latticeEnergies e := by
  sorry

/-- The BCC lattice has the minimal energy per unit volume among all lattices of covolume one.
This is the case $s = 1$ of the Sarnak–Strömbergsson conjecture. Computer-assisted proofs are given
in the preprints [MN26, Theorem 1] and [QCHL26, Theorem 1.2]. -/
@[category research solved, AMS 11 52]
theorem bcc_minimal_energy.variants.among_lattices :
    ∃ e, IsLatticeEnergyPerVolume bcc e ∧ IsLeast latticeEnergies e := by
  sorry

/-! ## Equilibrium configurations -/

/-- The potential $\Phi_{D^c}$ at $x$ of the charges and the background outside $D$, see
[Le22, Theorem 28]. If $x$ is a charge in $D$, its own term is left out, because $\Phi(x)$ then
already is the potential of everything except the charge at $x$. -/
noncomputable def outerPotential (X : Set ℝ³) (Φ : ℝ³ → ℝ) (D : Set ℝ³) (x : ℝ³) : ℝ :=
  Φ x - (∑ᶠ z ∈ (X ∩ D) \ {x}, 1 / dist x z) + ∫ y in D, 1 / dist x y

/-- The infinite set $X$ of charges is an equilibrium configuration of jellium with background
density one, potential $\Phi$ and chemical potential $\mu$. [Le22, Section IV.B] bases this
definition on [Le22, Theorem 28], in analogy to [Le22, Definition 11] for $s > d$. The fields are the
properties in that theorem for $s = 1$ and $d = 3$, and the absence of large holes from
Definition 11. The theorem finds such configurations as limits of minimizers in containers. To be
such a limit is not part of the definition. -/
structure IsEquilibrium (X : Set ℝ³) (Φ : ℝ³ → ℝ) (μ : ℝ) : Prop where
  infinite : X.Infinite
  separated : ∃ δ > 0, X.Pairwise fun x y ↦ δ ≤ dist x y
  /-- There are no large holes, [Le22, Definition 11 (ii)]. -/
  relativelyDense : ∃ R, ∀ p, ∃ x ∈ X, dist x p ≤ R
  continuousOn : ContinuousOn Φ Xᶜ
  locallyIntegrable : LocallyIntegrable Φ
  /-- At a charge, $\Phi$ stores the potential of everything else, [Le22, (79)]. -/
  tendsto : ∀ z ∈ X, Tendsto (fun x ↦ Φ x - 1 / dist x z) (𝓝[≠] z) (𝓝 (Φ z))
  /-- $-\Delta\Phi = 4\pi (\sum_{x \in X} \delta_x - 1)$ in the sense of distributions,
  [Le22, (81)]. -/
  poisson : ∀ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -∫ x, Φ x * Δ φ x = 4 * π * ((∑ᶠ x ∈ X, φ x) - ∫ x, φ x)
  /-- No change of the charges in a bounded region $D$ lowers the energy at the chemical potential
  $\mu$, [Le22, (82)]. The number of charges may change. We require this for every bounded
  measurable set $D$. -/
  stable : ∀ D, Bornology.IsBounded D → MeasurableSet D → ∀ Y ⊆ D, Y.Finite →
    (∑ᶠ x ∈ X ∩ D, outerPotential X Φ D x) + jelliumEnergy (X ∩ D) D 1 +
        μ * ((Y.ncard : ℝ) - (X ∩ D).ncard) ≤
      (∑ᶠ y ∈ Y, outerPotential X Φ D y) + jelliumEnergy Y D 1

/-- [Le22, Conjecture 38] says that the equilibrium configurations are exactly the translates of the
lattices of minimal energy. For $s = 1$ and $d = 3$ this is false as worded: there are equilibrium
configurations that are not a translate of any lattice. A Lean proof is in [Dr26]. It obtains them
as limits of minimizers on large $3$-spheres.

This does not contradict `bcc_minimal_energy`. It also leaves open whether the limits of minimizers
in containers in $\mathbb{R}^3$ are lattices. -/
@[category research solved, AMS 82]
theorem bcc_minimal_energy.variants.equilibrium_configurations :
    ¬ ∀ (X : Set ℝ³) (Φ : ℝ³ → ℝ) (μ : ℝ), IsEquilibrium X Φ μ →
      ∃ (L : Submodule ℤ ℝ³) (_ : DiscreteTopology L) (t : ℝ³), IsZLattice ℝ L ∧
        X = t +ᵥ (L : Set ℝ³) := by
  sorry

/-! ## Tests -/

@[category API, AMS 31 82]
theorem one_div_dist_le_one {x y : ℝ³} (h : y ∉ closedBall x 1) : ‖1 / dist x y‖ ≤ 1 := by
  rw [mem_closedBall, not_le, dist_comm] at h
  rw [Real.norm_of_nonneg (by positivity), div_le_one (by linarith)]
  exact h.le

/-- The integrals in `jelliumEnergy` exist if the background has finite volume. -/
@[category API, AMS 31 82]
theorem integrableOn_one_div_dist {Ω : Set ℝ³} (hΩ : MeasurableSet Ω)
    (hΩ' : volume Ω ≠ ⊤) (x : ℝ³) :
    IntegrableOn (fun y ↦ 1 / dist x y) Ω := by
  have h : LocallyIntegrable fun y : ℝ³ ↦ 1 / ‖y‖ :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
      (.of_forall fun y ↦ by simp [Real.rpow_neg_one])
      (measurable_const.div measurable_norm).aestronglyMeasurable
  have hb : IntegrableOn (fun y ↦ 1 / dist x y) (closedBall x 1) := by
    have := (measurePreserving_sub_right volume x).integrableOn_comp_preimage
      (measurableEmbedding_subRight x) |>.2 (h.integrableOn_isCompact (isCompact_closedBall 0 1))
    have hp : (fun y ↦ y - x) ⁻¹' closedBall 0 1 = closedBall x 1 := by ext; simp [dist_eq_norm]
    rw [hp] at this
    exact this.congr_fun (fun y _ ↦ by simp [dist_eq_norm, norm_sub_rev]) measurableSet_closedBall
  have hc : IntegrableOn (fun y ↦ 1 / dist x y) (Ω \ closedBall x 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) (measure_ne_top_of_subset sdiff_subset hΩ')
      (measurable_const.div (measurable_const.dist measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hΩ.diff measurableSet_closedBall)] with y hy
    exact one_div_dist_le_one hy.2
  exact (hb.union hc).mono_set fun y hy ↦ by by_cases h : y ∈ closedBall x 1 <;> simp_all

/-- The potential of a background of finite volume is bounded. -/
@[category API, AMS 31 82]
theorem exists_setIntegral_one_div_dist_le {Ω : Set ℝ³} (hΩ : MeasurableSet Ω)
    (hΩ' : volume Ω ≠ ⊤) :
    ∃ C, ∀ x, ∫ y in Ω, 1 / dist x y ≤ C := by
  refine ⟨(∫ y in closedBall (0 : ℝ³) 1, 1 / dist 0 y) + 1 * volume.real Ω, fun x ↦ ?_⟩
  rw [← integral_inter_add_sdiff measurableSet_closedBall (integrableOn_one_div_dist hΩ hΩ' x)
    (t := closedBall x 1)]
  have hB : volume (closedBall x 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  refine add_le_add ?_ ?_
  · have h : ∫ y in Ω ∩ closedBall x 1, 1 / dist x y ≤ ∫ y in closedBall x 1, 1 / dist x y :=
      setIntegral_mono_set (integrableOn_one_div_dist measurableSet_closedBall hB x)
        (.of_forall fun _ ↦ by positivity) (.of_forall inter_subset_right)
    refine h.trans_eq ?_
    have := (measurePreserving_add_left volume x).setIntegral_preimage_emb
      (measurableEmbedding_addLeft x) (fun y ↦ 1 / dist x y) (closedBall x 1)
    rw [← this]
    simp
  · refine (le_abs_self _).trans <| (norm_setIntegral_le_of_norm_le_const
      (measure_ne_top_of_subset sdiff_subset hΩ').lt_top
      fun y hy ↦ one_div_dist_le_one hy.2).trans ?_
    gcongr
    exact sdiff_subset

/-- Without a background, two charges have the energy $1/|x-y|$. -/
@[category test, AMS 82]
theorem jelliumEnergy_pair {x y : ℝ³} (h : x ≠ y) (Ω : Set ℝ³) :
    jelliumEnergy {x, y} Ω 0 = 1 / dist x y := by
  have : ({x, y} : Set ℝ³).offDiag = ({(x, y), (y, x)} : Set (ℝ³ × ℝ³)) := by
    ext ⟨a, b⟩; simp; grind
  rw [jelliumEnergy, this, finsum_mem_pair (by simp [h])]
  simp [dist_comm y x]

/-- In an equilibrium configuration the potential is at least $\mu$ away from the charges. At a
charge, the potential of everything else is at most $\mu$. -/
@[category test, AMS 82]
theorem IsEquilibrium.potential_bounds {X : Set ℝ³} {Φ : ℝ³ → ℝ} {μ : ℝ}
    (h : IsEquilibrium X Φ μ) (x : ℝ³) : (x ∉ X → μ ≤ Φ x) ∧ (x ∈ X → Φ x ≤ μ) := by
  have hs := h.stable {x} Bornology.isBounded_singleton (measurableSet_singleton x)
  constructor <;> intro hx
  · have h0 : X ∩ {x} = ∅ := by simpa using hx
    simpa [h0, outerPotential, jelliumEnergy] using hs {x} subset_rfl (finite_singleton x)
  · have h0 : X ∩ {x} = {x} := by simpa using hx
    simpa [h0, outerPotential, jelliumEnergy] using hs ∅ (empty_subset _) finite_empty

/-- The infimum in `minEnergy` is taken over a set that is bounded below. -/
@[category test, AMS 82]
theorem bddBelow_jelliumEnergy (N : ℕ) {Ω : Set ℝ³} (hΩ : MeasurableSet Ω)
    (hΩ' : volume Ω ≠ ⊤) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    BddBelow ((jelliumEnergy · Ω ρ) '' {X | X.encard = N ∧ X ⊆ closure Ω}) := by
  obtain ⟨C, hC⟩ := exists_setIntegral_one_div_dist_le hΩ hΩ'
  refine ⟨-(ρ * (N * C)), ?_⟩
  rintro _ ⟨X, ⟨hX, -⟩, rfl⟩
  have hf : X.Finite := finite_of_encard_eq_coe hX
  have h1 : 0 ≤ ∑ᶠ p ∈ X.offDiag, 1 / dist p.1 p.2 :=
    finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ by positivity
  have h2 : ∑ᶠ x ∈ X, ∫ y in Ω, 1 / dist x y ≤ N * C := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hf]
    refine (Finset.sum_le_card_nsmul _ _ C fun x _ ↦ hC x).trans_eq ?_
    rw [nsmul_eq_mul, ← ncard_eq_toFinset_card X hf, ncard, hX]
    rfl
  have h3 : 0 ≤ ∫ x in Ω, ∫ y in Ω, 1 / dist x y :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
  simp only [jelliumEnergy]
  have := mul_le_mul_of_nonneg_left h2 hρ
  have : 0 ≤ ρ ^ 2 / 2 * ∫ x in Ω, ∫ y in Ω, 1 / dist x y := by positivity
  linarith

/-- The infimum in `minEnergy` is taken over a nonempty set if the background is a ball. -/
@[category test, AMS 82]
theorem nonempty_configurations (N : ℕ) :
    {X : Set ℝ³ | X.encard = N ∧ X ⊆ closure (ballOfVolume N)}.Nonempty := by
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨∅, by simp⟩
  have h : (ballOfVolume N).Infinite :=
    infinite_of_mem_nhds 0 (ball_mem_nhds _ (by positivity))
  obtain ⟨X, hX, hX'⟩ := exists_subset_encard_eq (s := ballOfVolume N) (k := N)
    (by simp [h.encard_eq])
  exact ⟨X, hX', hX.trans subset_closure⟩

/-- `ballOfVolume v` has volume $v$. -/
@[category test, AMS 82]
theorem volume_ballOfVolume {v : ℝ} (hv : 0 ≤ v) : volume.real (ballOfVolume v) = v := by
  have h : ((3 * v / (4 * π)) ^ (1 / 3 : ℝ)) ^ 3 = 3 * v / (4 * π) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [ballOfVolume, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), h]
  field_simp

/-- A Wigner–Seitz cell is symmetric about the origin. -/
@[category test, AMS 52]
theorem neg_mem_wignerSeitzCell {L : Submodule ℤ ℝ³} {x : ℝ³} (hx : x ∈ wignerSeitzCell L) :
    -x ∈ wignerSeitzCell L := fun z hz h0 ↦ by
  simpa [dist_eq_norm, ← norm_neg (x + z), sub_eq_add_neg, add_comm] using
    hx (-z) (L.neg_mem hz) (by simpa)

/-- The translates of the Wigner–Seitz cell by the points of the lattice tile the space. -/
@[category API, AMS 52]
theorem isAddFundamentalDomain_wignerSeitzCell (L : Submodule ℤ ℝ³) [DiscreteTopology L]
    [IsZLattice ℝ L] : IsAddFundamentalDomain L (wignerSeitzCell L) := by
  refine ⟨MeasurableSet.nullMeasurableSet ?_, ?_, fun z w hzw ↦ ?_⟩
  · have : wignerSeitzCell L = ⋂ z : L, {x : ℝ³ | (z : ℝ³) ≠ 0 → ‖x‖ < dist x z} := by
      ext; simp [wignerSeitzCell]
    rw [this]
    refine .iInter fun z ↦ ?_
    by_cases hz : (z : ℝ³) = 0
    · simp [hz]
    · simpa [hz] using measurableSet_lt measurable_norm (measurable_id.dist measurable_const)
  · have h : ∀ᵐ x : ℝ³, ∀ z w : L, z ≠ w → dist x z ≠ dist x w := by
      refine ae_all_iff.2 fun z ↦ ae_all_iff.2 fun w ↦ ?_
      by_cases hzw : z = w
      · simp [hzw]
      have := Measure.addHaar_affineSubspace volume (AffineSubspace.perpBisector (z : ℝ³) w)
        (by simpa using hzw)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx _
      simpa [AffineSubspace.mem_perpBisector_iff_dist_eq] using hx
    filter_upwards [h] with x hx
    have hcl : IsClosed (L : Set ℝ³) := L.toAddSubgroup.isClosed_of_discreteTopology
    obtain ⟨z, hz, hxz⟩ := hcl.exists_infDist_eq_dist ⟨0, L.zero_mem⟩ x
    refine ⟨-⟨z, hz⟩, fun w hw hw0 ↦ ?_⟩
    have h1 : dist x z < dist x (z + w) := lt_of_le_of_ne
      (hxz ▸ infDist_le_dist_of_mem (L.add_mem hz hw))
      (hx ⟨z, hz⟩ ⟨z + w, L.add_mem hz hw⟩ (by simpa using hw0))
    have e : (-⟨z, hz⟩ : L) +ᵥ x = x - z := by
      rw [Submodule.vadd_def]; simp [neg_add_eq_sub]
    rw [e]
    simpa [dist_eq_norm, sub_sub] using h1
  · refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' : (w : ℝ³) + y = z + x := hxy
    have e : x - (w - z) = y := by rw [eq_sub_of_add_eq' hxy']; abel
    have h1 := hx (w - z) (L.sub_mem w.2 z.2) (by simpa [sub_eq_zero] using hzw.symm)
    have h2 := hy (z - w) (L.sub_mem z.2 w.2) (by simpa [sub_eq_zero] using hzw)
    rw [dist_eq_norm] at h1 h2
    rw [e] at h1
    rw [← e, show x - (w - z) - (z - w) = x by abel, e] at h2
    exact lt_asymm h1 h2

/-- The Wigner–Seitz cell of a lattice of covolume one has volume one. -/
@[category test, AMS 52]
theorem volume_wignerSeitzCell {L : Submodule ℤ ℝ³} (hL : L ∈ unitLattices) :
    volume.real (wignerSeitzCell L) = 1 := by
  obtain ⟨_, _, h⟩ := hL
  exact (ZLattice.covolume_eq_measure_fundamentalDomain L volume
    (isAddFundamentalDomain_wignerSeitzCell L)).symm.trans h

/-- The pieces of a lattice in `IsLatticeEnergyPerVolume` are neutral: the volume of the background
is the number of charges. -/
@[category test, AMS 52 82]
theorem volume_iUnion_wignerSeitzCell {L : Submodule ℤ ℝ³} (hL : L ∈ unitLattices) (R : ℝ) :
    volume.real (⋃ z ∈ (L : Set ℝ³) ∩ ball 0 R, z +ᵥ wignerSeitzCell L) =
      ((L : Set ℝ³) ∩ ball 0 R).ncard := by
  have h1 := volume_wignerSeitzCell hL
  obtain ⟨_, _, -⟩ := hL
  have hF := isAddFundamentalDomain_wignerSeitzCell L
  have hfin : ((L : Set ℝ³) ∩ ball 0 R).Finite := by
    rw [inter_comm]
    exact finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_ball
      L.toAddSubgroup.isClosed_of_discreteTopology
  rw [ncard_eq_toFinset_card _ hfin]
  have : (⋃ z ∈ (L : Set ℝ³) ∩ ball 0 R, z +ᵥ wignerSeitzCell L) =
      ⋃ z ∈ hfin.toFinset, z +ᵥ wignerSeitzCell L := by simp
  have hz (z : ℝ³) : volume (z +ᵥ wignerSeitzCell L) = volume (wignerSeitzCell L) :=
    measure_vadd _ _ _
  have hne : volume (wignerSeitzCell L) ≠ ⊤ := fun h ↦ by simp [measureReal_def, h] at h1
  rw [this, measureReal_biUnion_finset₀ ?_ ?_ fun z _ ↦ by rwa [hz]]
  · rw [Finset.sum_congr rfl fun z _ ↦ show volume.real (z +ᵥ wignerSeitzCell L) = 1 by
      rw [measureReal_def, hz, ← measureReal_def, h1]]
    simp
  · intro z hz w hw hzw
    exact hF.aedisjoint (i := ⟨z, (hfin.mem_toFinset.1 hz).1⟩)
      (j := ⟨w, (hfin.mem_toFinset.1 hw).1⟩) (by simpa using hzw)
  · exact fun z _ ↦ hF.nullMeasurableSet.vadd z

/-- The points of `bcc` are the corners and the centres of the cubes with side $2^{1/3}$. -/
@[category test, AMS 52]
theorem mem_bcc_iff {x : ℝ³} : x ∈ bcc ↔ ∃ m : Fin 3 → ℤ,
    (∀ i, x i = 2 ^ (1 / 3 : ℝ) * m i) ∨ ∀ i, x i = 2 ^ (1 / 3 : ℝ) * (m i + 1 / 2) := by
  rw [bcc, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := Int.even_or_odd' (n 0 + n 1 + n 2)
    refine ⟨fun i ↦ k - n i, hk.imp (fun hk i ↦ ?_) fun hk i ↦ ?_⟩ <;>
    · have hk' := congrArg (Int.cast : ℤ → ℝ) hk
      push_cast at hk'
      fin_cases i <;> simp [-one_div, Fin.sum_univ_three, bccVector] <;>
        linear_combination (2 ^ (1 / 3 : ℝ) / 2 : ℝ) * hk'
  · rintro ⟨m, h | h⟩
    · refine ⟨![m 1 + m 2, m 0 + m 2, m 0 + m 1], ?_⟩
      ext j
      rw [h j]
      fin_cases j <;> simp [-one_div, Fin.sum_univ_three, bccVector] <;> ring
    · refine ⟨![m 1 + m 2 + 1, m 0 + m 2 + 1, m 0 + m 1 + 1], ?_⟩
      ext j
      rw [h j]
      fin_cases j <;> simp [-one_div, Fin.sum_univ_three, bccVector] <;> ring

/-- `bcc` is a lattice with one point per unit volume. -/
@[category test, AMS 52]
theorem bcc_mem_unitLattices : bcc ∈ unitLattices := by
  have hdet : (Matrix.of fun i j ↦ bccVector j i).det = 1 := by
    have h : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [Matrix.det_fin_three]
    simp [-one_div, bccVector]
    linear_combination (1 / 2 : ℝ) * h
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb₀ : b₀.toMatrix bccVector = Matrix.of fun i j ↦ bccVector j i := by
    ext i j; simp [b₀, Module.Basis.toMatrix_apply]
  have hu : IsUnit (b₀.det bccVector) := by rw [Module.Basis.det_apply, hb₀, hdet]; exact isUnit_one
  have hli := (Module.Basis.is_basis_iff_det b₀).2 hu
  let b := Module.Basis.mk hli.1 hli.2.ge
  have hb : ⇑b = bccVector := Module.Basis.coe_mk _ _
  have hbcc : bcc = Submodule.span ℤ (range b) := by rw [hb, bcc]
  have hd : DiscreteTopology bcc := by rw [hbcc]; infer_instance
  have hz : IsZLattice ℝ bcc := ⟨by rw [hbcc]; exact ZSpan.span_top b⟩
  refine ⟨hd, hz, ?_⟩
  let b' : Module.Basis (Fin 3) ℤ bcc := (b.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hbcc.symm)
  have hb' : ((↑) : bcc → ℝ³) ∘ b' = bccVector := by ext i : 1; simp [b', hb]
  rw [ZLattice.covolume_eq_det_mul_measureReal bcc volume b' b₀, hb', Module.Basis.det_apply, hb₀,
    hdet, measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ volume)]
  simp [Measure.real, b₀, OrthonormalBasis.volume_parallelepiped]

/-- The two variants about lattices together give `bcc_minimal_energy`. -/
@[category test, AMS 52 82]
theorem bcc_minimal_energy_of_variants
    (h₁ : ∃ e, IsMinEnergyPerVolume e ∧ IsLeast latticeEnergies e)
    (h₂ : ∃ e, IsLatticeEnergyPerVolume bcc e ∧ IsLeast latticeEnergies e) :
    ∃ e, IsMinEnergyPerVolume e ∧ IsLatticeEnergyPerVolume bcc e := by
  obtain ⟨e, he, hl⟩ := h₁
  obtain ⟨e', he', hl'⟩ := h₂
  exact ⟨e, he, hl.unique hl' ▸ he'⟩

end Arxiv.«2202.09240»
