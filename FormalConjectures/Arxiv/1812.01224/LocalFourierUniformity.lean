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
# Local Fourier uniformity of the Liouville function

For $X \ge 1$ and a window length $H = H(X)$, local Fourier uniformity asserts that on almost
every short interval $(x, x + H]$ with $X \le x < 2X$, the Liouville function $\lambda$ has no
correlation with any linear phase $e(\alpha n)$. The frequency $\alpha = \alpha(x)$ may depend on
the interval: the supremum over $\alpha$ is *inside* the average over $x$. With the supremum
outside, the statement is a theorem [MRT15, Theorem 1.3].

This is the case $s = 1$ of the local higher order Fourier uniformity conjecture
[MRT18, Conjecture 1.1], and the Fourier uniformity conjecture [Pi26, Conjecture 1.1].
[KLRT24, (1.4)] is the ordinary (Cesàro) form with $H$ fixed, and [KLRT24, (1.5) with
$C = \mathbb{T}$] is the logarithmically averaged form. The logarithmic forms for all $s \ge 1$
[Ta16, Conjecture 1.7] are equivalent to the logarithmically averaged Chowla and Sarnak
conjectures [Ta16, Theorem 1.8].

The conjecture is known for $H = X^{\theta}$ [MRT18, Theorem 1.2] and for
$H \ge \exp((\log X)^{2/5 + \varepsilon})$ [Pi26, Theorem 1.2]. It is open for $H \to \infty$
arbitrarily slowly, in both the ordinary and the logarithmic form.

*References:*
- [MRT15] K. Matomäki, M. Radziwiłł and T. Tao, *An averaged form of Chowla's conjecture*,
  Algebra & Number Theory **9** (2015), no. 9, 2167–2196.
  [arXiv:1503.05121](https://arxiv.org/abs/1503.05121)
- [MRT18] K. Matomäki, M. Radziwiłł and T. Tao, *Fourier uniformity of bounded multiplicative
  functions in short intervals on average*, Invent. Math. **220** (2020), 1–58.
  [arXiv:1812.01224](https://arxiv.org/abs/1812.01224)
- [Ta16] T. Tao, *Equivalence of the logarithmically averaged Chowla and Sarnak conjectures*,
  in *Number Theory – Diophantine Problems, Uniform Distribution and Applications*, Springer,
  Cham (2017), 391–421. [arXiv:1605.04628](https://arxiv.org/abs/1605.04628)
- [KLRT24] A. Kanigowski, M. Lemańczyk, F. K. Richter and J. Teräväinen, *On the local Fourier
  uniformity problem for small sets*, Int. Math. Res. Not. IMRN (2024).
  [arXiv:2310.05528](https://arxiv.org/abs/2310.05528)
- [Pi26] C. Pilatte, *Improved bounds for the Fourier uniformity conjecture*, preprint (2026).
  [arXiv:2604.26564](https://arxiv.org/abs/2604.26564)
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Arxiv.«1812.01224»

/- ## Definitions -/

/-- The additive character $e(x) = e^{2 \pi i x}$. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- The Liouville function $\lambda(n) = (-1)^{\Omega(n)}$, as a complex sequence (with
$\lambda(0) = 0$; only $n \ge 1$ is ever used). -/
noncomputable def liouvilleC (n : ℕ) : ℂ := (ArithmeticFunction.liouville n : ℂ)

/-- The short exponential sum
$S_g(x, H, \alpha) = \sum_{x < n \le x + H} g(n) e(-\alpha n)$,
at a frequency $\alpha \in \mathbb{R}/\mathbb{Z}$. The factor `fourier (-n) α` is $e(-n\alpha)$;
see `expSum_coe`. -/
noncomputable def expSum (g : ℕ → ℂ) (x H : ℕ) (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ Ioc x (x + H), g n * fourier (-(n : ℤ)) α

/-- The local supremum $\sup_{\alpha \in \mathbb{R}/\mathbb{Z}} |S_g(x, H, \alpha)|$.
The set of values is bounded above (`bddAbove_range_norm_expSum`), so this is a true supremum. It is
at most $H$ when $g$ is 1-bounded (`localSup_le`), and it equals the supremum over
$\alpha \in \mathbb{R}$ (`localSup_eq_iSup_real`). -/
noncomputable def localSup (g : ℕ → ℂ) (x H : ℕ) : ℝ :=
  ⨆ α : AddCircle (1 : ℝ), ‖expSum g x H α‖

/-- The normalised dyadic average
$\frac{1}{HX} \sum_{X \le x < 2X} \sup_{\alpha} |S_g(x, H, \alpha)|$
(sum over integers $x$, as in [Pi26, (1)]). -/
noncomputable def ordAvg (g : ℕ → ℂ) (H X : ℕ) : ℝ :=
  (∑ x ∈ Ico X (2 * X), localSup g x H) / ((H : ℝ) * X)

/-- The Cesàro average $\mathbb{E}_{n \le X} a(n) = \frac{1}{X} \sum_{1 \le n \le X} a(n)$. -/
noncomputable def cesaroAvg (a : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 X, a n) / X

/-- The logarithmic average
$\mathbb{E}^{\log}_{n \le X} a(n) = \frac{1}{\log X} \sum_{1 \le n \le X} \frac{a(n)}{n}$,
normalised as in [KLRT24, §1]. -/
noncomputable def logAvg (a : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 X, a n / n) / Real.log X

/-- Ordinary local Fourier uniformity for $g$: for every $H = H(X) \to \infty$ with
$H(X) \le X$,
$\sum_{X \le x < 2X} \sup_{\alpha} |\sum_{x < n \le x + H} g(n) e(-\alpha n)| = o(HX)$. -/
def LFUOrd (g : ℕ → ℂ) : Prop :=
  ∀ H : ℕ → ℕ, Tendsto H atTop atTop → (∀ᶠ X in atTop, H X ≤ X) →
    Tendsto (fun X : ℕ ↦ ordAvg g (H X) X) atTop (𝓝 0)

/-- Ordinary local Fourier uniformity for $g$ with $H$ fixed [KLRT24, (1.4)]:
$\lim_{H \to \infty} \limsup_{X \to \infty} \mathbb{E}_{m \le X} \sup_{\alpha}
|\mathbb{E}_{h \le H} g(m + h) e(h\alpha)| = 0$.
The average $\mathbb{E}_{h \le H}$ is `localSup g m H / H` by `localSup_div_eq_iSup_avg`. -/
def LFUOrdFixed (g : ℕ → ℂ) : Prop :=
  Tendsto (fun H : ℕ ↦ limsup (fun X : ℕ ↦ cesaroAvg (fun m ↦ localSup g m H / H) X) atTop)
    atTop (𝓝 0)

/-- Logarithmically averaged local Fourier uniformity for $g$ [KLRT24, (1.5) with
$C = \mathbb{T}$]:
$\lim_{H \to \infty} \limsup_{X \to \infty} \mathbb{E}^{\log}_{m \le X} \sup_{\alpha}
|\mathbb{E}_{h \le H} g(m + h) e(h\alpha)| = 0$. -/
def LFULog (g : ℕ → ℂ) : Prop :=
  Tendsto (fun H : ℕ ↦ limsup (fun X : ℕ ↦ logAvg (fun m ↦ localSup g m H / H) X) atTop)
    atTop (𝓝 0)

/- ## Basic API -/

/-- `fourier n` takes values on the unit circle. -/
@[category API, AMS 11]
theorem norm_fourier (n : ℤ) (α : AddCircle (1 : ℝ)) : ‖fourier n α‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

/-- On a real representative, `fourier (-n) α` is $e(-n\alpha)$, so `expSum` is the sum
$\sum_{x < n \le x + H} g(n) e(-\alpha n)$ of [MRT18]. -/
@[category API, AMS 11]
theorem expSum_coe (g : ℕ → ℂ) (x H : ℕ) (α : ℝ) :
    expSum g x H α = ∑ n ∈ Ioc x (x + H), g n * e (-(α * n)) := by
  unfold expSum e
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- The trivial bound $|S_g(x, H, \alpha)| \le \sum_{x < n \le x + H} |g(n)|$. -/
@[category API, AMS 11]
theorem norm_expSum_le (g : ℕ → ℂ) (x H : ℕ) (α : AddCircle (1 : ℝ)) :
    ‖expSum g x H α‖ ≤ ∑ n ∈ Ioc x (x + H), ‖g n‖ := by
  unfold expSum
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, norm_fourier, mul_one]

/-- The values $|S_g(x, H, \alpha)|$ are bounded above, so `localSup` is a true supremum. -/
@[category API, AMS 11]
theorem bddAbove_range_norm_expSum (g : ℕ → ℂ) (x H : ℕ) :
    BddAbove (Set.range fun α ↦ ‖expSum g x H α‖) :=
  ⟨_, by rintro _ ⟨α, rfl⟩; exact norm_expSum_le g x H α⟩

/-- Each $|S_g(x, H, \alpha)|$ is at most `localSup g x H`. -/
@[category API, AMS 11]
theorem norm_expSum_le_localSup (g : ℕ → ℂ) (x H : ℕ) (α : AddCircle (1 : ℝ)) :
    ‖expSum g x H α‖ ≤ localSup g x H :=
  le_ciSup (bddAbove_range_norm_expSum g x H) α

/-- `localSup` is nonnegative. -/
@[category API, AMS 11]
theorem localSup_nonneg (g : ℕ → ℂ) (x H : ℕ) : 0 ≤ localSup g x H :=
  (norm_nonneg _).trans (norm_expSum_le_localSup g x H 0)

/-- $\sup_\alpha |S_g(x, H, \alpha)| \le \sum_{x < n \le x + H} |g(n)|$. -/
@[category API, AMS 11]
theorem localSup_le_sum (g : ℕ → ℂ) (x H : ℕ) :
    localSup g x H ≤ ∑ n ∈ Ioc x (x + H), ‖g n‖ :=
  ciSup_le (norm_expSum_le g x H)

/-- **The trivial bound** $\sup_\alpha |S_g(x, H, \alpha)| \le H$ for 1-bounded $g$. -/
@[category API, AMS 11]
theorem localSup_le {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (x H : ℕ) : localSup g x H ≤ H := by
  refine (localSup_le_sum g x H).trans ?_
  calc ∑ n ∈ Ioc x (x + H), ‖g n‖ ≤ ∑ n ∈ Ioc x (x + H), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ hg n
    _ = H := by simp

/-- `localSup` is the supremum over all real frequencies, as in [MRT18, Theorem 1.2]. -/
@[category API, AMS 11]
theorem localSup_eq_iSup_real (g : ℕ → ℂ) (x H : ℕ) :
    localSup g x H = ⨆ α : ℝ, ‖∑ n ∈ Ioc x (x + H), g n * e (-(α * n))‖ := by
  have hs : Function.Surjective (fun a : ℝ ↦ (a : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.mk_surjective
  rw [localSup, ← hs.iSup_comp]
  simp only [expSum_coe]

/-- `fourier (-n) α = fourier n (-α)`. -/
@[category API, AMS 11]
theorem fourier_neg_eq (n : ℤ) (α : AddCircle (1 : ℝ)) : fourier (-n) α = fourier n (-α) := by
  simp only [fourier_apply, neg_smul, smul_neg]

/-- Re-indexing $n = m + h$: $|S_g(m, H, \alpha)| = |\sum_{1 \le h \le H} g(m + h) e(-h\alpha)|$. -/
@[category API, AMS 11]
theorem norm_expSum_eq_shift (g : ℕ → ℂ) (m H : ℕ) (α : AddCircle (1 : ℝ)) :
    ‖expSum g m H α‖ = ‖∑ h ∈ Icc 1 H, g (m + h) * fourier (h : ℤ) (-α)‖ := by
  have hre : ∀ f : ℕ → ℂ, ∑ n ∈ Ioc m (m + H), f n = ∑ h ∈ Icc 1 H, f (m + h) := by
    intro f
    rw [← Finset.Icc_add_one_left_eq_Ioc, ← Finset.map_add_left_Icc, Finset.sum_map]
    rfl
  have key : expSum g m H α =
      fourier (-(m : ℤ)) α * ∑ h ∈ Icc 1 H, g (m + h) * fourier (h : ℤ) (-α) := by
    rw [expSum, hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← fourier_neg_eq]
    have hc : (-((m + h : ℕ) : ℤ)) = -(m : ℤ) + -(h : ℤ) := by push_cast; ring
    rw [hc, fourier_add]
    ring
  rw [key, norm_mul, norm_fourier, one_mul]

/-- `localSup g m H / H` is the quantity
$\sup_{\alpha \in \mathbb{T}} |\mathbb{E}_{h \le H} g(m + h) e(h\alpha)|$ of [KLRT24, (1.4) and
(1.5)]. -/
@[category API, AMS 11]
theorem localSup_div_eq_iSup_avg (g : ℕ → ℂ) (m H : ℕ) :
    localSup g m H / H =
      ⨆ α : AddCircle (1 : ℝ), ‖(H : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, g (m + h) * fourier (h : ℤ) α‖ := by
  have h1 : localSup g m H =
      ⨆ α : AddCircle (1 : ℝ), ‖∑ h ∈ Icc 1 H, g (m + h) * fourier (h : ℤ) α‖ := by
    simp_rw [localSup, norm_expSum_eq_shift]
    exact neg_surjective.iSup_comp
      (fun α : AddCircle (1 : ℝ) ↦ ‖∑ h ∈ Icc 1 H, g (m + h) * fourier (h : ℤ) α‖)
  simp_rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [h1, div_eq_inv_mul, Real.mul_iSup_of_nonneg (by positivity)]

/- ## The conjectures -/

/-- **Local Fourier uniformity** [MRT18, Conjecture 1.1 with $s = 1$], [Pi26, Conjecture 1.1]:
for every $H = H(X) \to \infty$ with $H(X) \le X$,
$$\sum_{X \le x < 2X} \sup_{\alpha \in \mathbb{R}/\mathbb{Z}}
\Big|\sum_{x < n \le x + H} \lambda(n) e(-\alpha n)\Big| = o(HX) \quad (X \to \infty).$$
The frequency $\alpha$ may depend on $x$. [MRT18] state the conjecture for $s$-step nilsequences;
for $s = 1$ it reduces to linear phases by Fourier expansion [MRT18, §1]. [MRT18] integrate over
real $x \in [X, 2X]$; [Pi26] sum over integers $x$, with $x \le n < x + H$ and $e(n\alpha)$. These
forms differ by $O(X) = o(HX)$. The bound $H \le X$ is added here: neither [MRT18] nor [Pi26]
assumes it. For $H \ge X$ the estimate follows from Davenport's bound [MRT18, §1]. -/
@[category research open, AMS 11]
theorem local_fourier_uniformity : LFUOrd liouvilleC := by
  sorry

/-- **Logarithmically averaged local Fourier uniformity** [KLRT24, (1.5) with $C = \mathbb{T}$]:
$$\lim_{H \to \infty} \limsup_{X \to \infty} \mathbb{E}^{\log}_{m \le X}
\sup_{\alpha \in \mathbb{T}} \Big|\mathbb{E}_{h \le H} \lambda(m + h) e(h\alpha)\Big| = 0.$$
It is the case $t = 1$ of [KLRT24, (1.2)] restricted to linear phases; by Fourier expansion the
two are equivalent [KLRT24, §1.2]. The case $s = 1$, $\omega = X$ of [Ta16, Conjecture 1.7]
implies it: [Ta16] asks for a bound that is uniform in $2 \le H \le \omega \le X$, whereas here
$X \to \infty$ for each fixed $H$. The ordinary form `local_fourier_uniformity` also implies it;
the converse is not known. -/
@[category research open, AMS 11]
theorem local_fourier_uniformity.variants.log : LFULog liouvilleC := by
  sorry

/-- **Local Fourier uniformity with $H$ fixed** [KLRT24, (1.4)]:
$$\lim_{H \to \infty} \limsup_{X \to \infty} \mathbb{E}_{m \le X}
\sup_{\alpha \in \mathbb{T}} \Big|\mathbb{E}_{h \le H} \lambda(m + h) e(h\alpha)\Big| = 0.$$
[KLRT24, §1.2] note that by Fourier expansion it is equivalent to the case $t = 1$ of the Cesàro
form [KLRT24, (1.1)]. It is equivalent to `local_fourier_uniformity`, by a diagonal argument in
$H$. -/
@[category research open, AMS 11]
theorem local_fourier_uniformity.variants.fixed_window : LFUOrdFixed liouvilleC := by
  sorry

/- ## Solved variants -/

/-- **Supremum outside** [MRT15, Theorem 1.3]: for every $H = H(X) \to \infty$ with
$H(X) \le X$,
$$\sup_{\alpha \in \mathbb{R}/\mathbb{Z}} \sum_{X \le x < 2X}
\Big|\sum_{x < n \le x + H} \lambda(n) e(-\alpha n)\Big| = o(HX).$$
[MRT15] prove the quantitative bound
$\sup_\alpha \int_0^X |\sum_{x \le n \le x + H} \lambda(n) e(\alpha n)| \, dx
\ll ((\log \log H)/\log H + (\log X)^{-1/700}) HX$ for $10 \le H \le X$; restricting to
$x \in [X, 2X]$ and summing over integers changes this by $O(X)$, and the sign of $\alpha$ is
immaterial. -/
@[category research solved, AMS 11]
theorem local_fourier_uniformity.variants.sup_outside (H : ℕ → ℕ)
    (hH : Tendsto H atTop atTop) (hHX : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ ↦ (⨆ α : AddCircle (1 : ℝ),
        ∑ x ∈ Ico X (2 * X), ‖expSum liouvilleC x (H X) α‖) / ((H X : ℝ) * X))
      atTop (𝓝 0) := by
  sorry

/-- **Local Fourier uniformity at power scales** [MRT18, Theorem 1.2]: for fixed
$\theta \in (0, 1)$ and $H = X^{\theta}$,
$\int_X^{2X} \sup_\alpha |\sum_{x < n \le x + H} \lambda(n) e(-\alpha n)| \, dx = o(XH)$.
Stated with the integer sum over $X \le x < 2X$ and $H = \lfloor X^\theta \rfloor$. For integer $x$
the sum over $x < n \le x + X^{\theta}$ only depends on $\lfloor X^\theta \rfloor$; for the real $x$
of [MRT18] flooring can remove one endpoint term, and passing from the integral to the integer sum
changes the total by $O(X) = o(XH)$, so the limit below is unaffected. -/
@[category research solved, AMS 11]
theorem local_fourier_uniformity.variants.power_scale (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    Tendsto (fun X : ℕ ↦ ordAvg liouvilleC ⌊(X : ℝ) ^ θ⌋₊ X) atTop (𝓝 0) := by
  sorry

/-- **Local Fourier uniformity above $\exp((\log X)^{2/5 + \varepsilon})$** [Pi26, Theorem 1.2]:
for fixed $\varepsilon > 0$ and every $H = H(X)$ with
$\exp((\log X)^{2/5 + \varepsilon}) \le H(X) \le X$,
$\sum_{X \le x < 2X} \sup_{\alpha} |\sum_{x < n \le x + H} \lambda(n) e(-\alpha n)| = o(HX)$.
[Pi26] use $x \le n < x + H$ and $e(n\alpha)$, which changes the sum by $O(X)$, and do not assume
$H \le X$. The two bounds on $H$ can hold together only for $\varepsilon < 3/5$. As of December
2026 [Pi26] is a preprint and not yet peer-reviewed. -/
@[category research solved, AMS 11]
theorem local_fourier_uniformity.variants.pilatte (ε : ℝ) (hε : 0 < ε) (H : ℕ → ℕ)
    (hH : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X ^ (2 / 5 + ε)) ≤ H X)
    (hHX : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ ↦ ordAvg liouvilleC (H X) X) atTop (𝓝 0) := by
  sorry

/- ## The ordinary form implies the solved variants -/

/-- The supremum inside dominates the supremum outside. -/
@[category API, AMS 11]
theorem iSup_sum_le_sum_localSup (g : ℕ → ℂ) (X H : ℕ) :
    ⨆ α : AddCircle (1 : ℝ), ∑ x ∈ Ico X (2 * X), ‖expSum g x H α‖ ≤
      ∑ x ∈ Ico X (2 * X), localSup g x H :=
  ciSup_le fun α ↦ Finset.sum_le_sum fun x _ ↦ norm_expSum_le_localSup g x H α

/-- `LFUOrd` implies the supremum-outside form of
`local_fourier_uniformity.variants.sup_outside`. -/
@[category API, AMS 11]
theorem LFUOrd.sup_outside {g : ℕ → ℂ} (h : LFUOrd g) (H : ℕ → ℕ)
    (hH : Tendsto H atTop atTop) (hHX : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ ↦ (⨆ α : AddCircle (1 : ℝ),
        ∑ x ∈ Ico X (2 * X), ‖expSum g x (H X) α‖) / ((H X : ℝ) * X))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun X ↦ ?_) (fun X ↦ ?_) (h H hH hHX)
  · have hb : BddAbove (Set.range fun α : AddCircle (1 : ℝ) ↦
        ∑ x ∈ Ico X (2 * X), ‖expSum g x (H X) α‖) :=
      ⟨_, by rintro _ ⟨α, rfl⟩; exact Finset.sum_le_sum fun x _ ↦
        norm_expSum_le_localSup g x (H X) α⟩
    exact div_nonneg ((Finset.sum_nonneg fun x _ ↦ norm_nonneg _).trans (le_ciSup hb 0))
      (by positivity)
  · exact div_le_div_of_nonneg_right (iSup_sum_le_sum_localSup g X (H X)) (by positivity)

/-- `LFUOrd` implies the range of `local_fourier_uniformity.variants.pilatte`. -/
@[category API, AMS 11]
theorem LFUOrd.pilatte {g : ℕ → ℂ} (h : LFUOrd g) (ε : ℝ) (hε : 0 < ε) (H : ℕ → ℕ)
    (hH : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X ^ (2 / 5 + ε)) ≤ H X)
    (hHX : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ ↦ ordAvg g (H X) X) atTop (𝓝 0) := by
  refine h H ?_ hHX
  have h1 : Tendsto (fun X : ℕ ↦ Real.exp (Real.log X ^ (2 / 5 + ε))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  exact tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop hH h1)

/-- `LFUOrd` implies the power scales of `local_fourier_uniformity.variants.power_scale`. -/
@[category API, AMS 11]
theorem LFUOrd.power_scale {g : ℕ → ℂ} (h : LFUOrd g) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    Tendsto (fun X : ℕ ↦ ordAvg g ⌊(X : ℝ) ^ θ⌋₊ X) atTop (𝓝 0) := by
  refine h (fun X ↦ ⌊(X : ℝ) ^ θ⌋₊) ?_ ?_
  · exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hθ₀).comp tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop 1] with X hX
    refine Nat.floor_le_of_le ?_
    calc (X : ℝ) ^ θ ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hθ₁.le
      _ = X := Real.rpow_one _

/- ## Elementary bounds on the averages -/

/-- The normalised local supremum `localSup g m H / H` is nonnegative. -/
@[category API, AMS 11]
theorem localSup_div_nonneg (g : ℕ → ℂ) (m H : ℕ) : 0 ≤ localSup g m H / H :=
  div_nonneg (localSup_nonneg g m H) (Nat.cast_nonneg H)

/-- The normalised local supremum is at most $1$ for 1-bounded $g$. -/
@[category API, AMS 11]
theorem localSup_div_le_one {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (m H : ℕ) :
    localSup g m H / H ≤ 1 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  · exact (div_le_one (by exact_mod_cast hH)).2 (localSup_le hg m H)

/-- `ordAvg` is nonnegative. -/
@[category API, AMS 11]
theorem ordAvg_nonneg (g : ℕ → ℂ) (H X : ℕ) : 0 ≤ ordAvg g H X :=
  div_nonneg (Finset.sum_nonneg fun x _ ↦ localSup_nonneg g x H) (by positivity)

/-- The normalised average of `local_fourier_uniformity` lies in $[0, 1]$ for 1-bounded $g$. -/
@[category API, AMS 11]
theorem ordAvg_le_one {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (H X : ℕ) : ordAvg g H X ≤ 1 := by
  rcases Nat.eq_zero_or_pos (H * X) with h0 | hpos
  · have h0' : (H : ℝ) * X = 0 := by exact_mod_cast h0
    simp [ordAvg, h0']
  rw [ordAvg, div_le_one (by exact_mod_cast hpos)]
  calc ∑ x ∈ Ico X (2 * X), localSup g x H ≤ ∑ x ∈ Ico X (2 * X), (H : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ localSup_le hg x H
    _ = H * X := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * X - X = X by omega, nsmul_eq_mul]
        ring

/-- The Cesàro average of a nonnegative sequence is nonnegative. -/
@[category API, AMS 11]
theorem cesaroAvg_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (X : ℕ) : 0 ≤ cesaroAvg a X :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ ha n) (Nat.cast_nonneg X)

/-- The Cesàro average of a sequence bounded by $1$ is at most $1$. -/
@[category API, AMS 11]
theorem cesaroAvg_le_one {a : ℕ → ℝ} (ha : ∀ n, a n ≤ 1) (X : ℕ) : cesaroAvg a X ≤ 1 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [cesaroAvg]
  rw [cesaroAvg, div_le_one (by exact_mod_cast hX)]
  calc ∑ n ∈ Icc 1 X, a n ≤ ∑ n ∈ Icc 1 X, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ ha n
    _ = X := by simp

/-- $\sum_{n \le X} 1/n \le 1 + \log X$. -/
@[category API, AMS 11]
theorem sum_Icc_inv_le (X : ℕ) : ∑ n ∈ Icc 1 X, (1 : ℝ) / n ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- $\log(X + 1) \le \sum_{n \le X} 1/n$. -/
@[category API, AMS 11]
theorem log_add_one_le_sum_Icc_inv (X : ℕ) :
    Real.log (X + 1) ≤ ∑ n ∈ Icc 1 X, (1 : ℝ) / n := by
  have h := log_add_one_le_harmonic X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- The logarithmic average of a nonnegative sequence is nonnegative. -/
@[category API, AMS 11]
theorem logAvg_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (X : ℕ) : 0 ≤ logAvg a X :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ div_nonneg (ha n) (Nat.cast_nonneg n))
    (Real.log_natCast_nonneg X)

/-- The logarithmic average of a sequence bounded by $1$ is at most $2$ once $\log X \ge 1$. -/
@[category API, AMS 11]
theorem logAvg_le_two {a : ℕ → ℝ} (ha : ∀ n, a n ≤ 1) {X : ℕ} (hlog : 1 ≤ Real.log X) :
    logAvg a X ≤ 2 := by
  rw [logAvg, div_le_iff₀ (by linarith)]
  calc ∑ n ∈ Icc 1 X, a n / n ≤ ∑ n ∈ Icc 1 X, (1 : ℝ) / n :=
        Finset.sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right (ha n) (Nat.cast_nonneg n)
    _ ≤ 1 + Real.log X := sum_Icc_inv_le X
    _ ≤ 2 * Real.log X := by linarith

/-- For a family $F(H, X) \in [0, B]$, $\lim_{H} \limsup_{X} F(H, X) = 0$ (with Mathlib's
`limsup`) holds iff $\forall \varepsilon > 0$, for all large $H$, for all large $X$,
$F(H, X) < \varepsilon$. So the `limsup` in `LFULog` and `LFUOrdFixed` is not a junk value. -/
@[category API, AMS 11]
theorem tendsto_limsup_iff {F : ℕ → ℕ → ℝ} {B : ℝ} (h0 : ∀ H X, 0 ≤ F H X)
    (hB : ∀ H, ∀ᶠ X in atTop, F H X ≤ B) :
    Tendsto (fun H ↦ limsup (F H) atTop) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ H in atTop, ∀ᶠ X in atTop, F H X < ε := by
  have hbdd : ∀ H, IsBoundedUnder (· ≤ ·) atTop (F H) :=
    fun H ↦ isBoundedUnder_of_eventually_le (hB H)
  have hcob : ∀ H, IsCoboundedUnder (· ≤ ·) atTop (F H) :=
    fun H ↦ isCoboundedUnder_le_of_le atTop (h0 H)
  constructor
  · intro h ε hε
    filter_upwards [h.eventually (gt_mem_nhds hε)] with H hH
    exact eventually_lt_of_limsup_lt hH (hbdd H)
  · intro h
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun H ↦ ?_, fun a ha ↦ ?_⟩
    · exact ha.trans_le (le_limsup_of_frequently_le (Frequently.of_forall (h0 H)) (hbdd H))
    · filter_upwards [h (a / 2) (by linarith)] with H hH
      exact (limsup_le_of_le (hcob H) (hH.mono fun X hX ↦ hX.le)).trans_lt (by linarith)

/-- `LFULog` in $\varepsilon$ form. -/
@[category API, AMS 11]
theorem lfuLog_iff {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) :
    LFULog g ↔ ∀ ε > 0, ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      logAvg (fun m ↦ localSup g m H / H) X < ε :=
  tendsto_limsup_iff (F := fun H X ↦ logAvg (fun m ↦ localSup g m H / H) X) (B := 2)
    (fun H X ↦ logAvg_nonneg (fun m ↦ localSup_div_nonneg g m H) X)
    (fun H ↦ ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1).mono
      fun _ hX ↦ logAvg_le_two (fun m ↦ localSup_div_le_one hg m H) hX)

/-- `LFUOrdFixed` in $\varepsilon$ form. -/
@[category API, AMS 11]
theorem lfuOrdFixed_iff {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) :
    LFUOrdFixed g ↔ ∀ ε > 0, ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      cesaroAvg (fun m ↦ localSup g m H / H) X < ε :=
  tendsto_limsup_iff (F := fun H X ↦ cesaroAvg (fun m ↦ localSup g m H / H) X) (B := 1)
    (fun H X ↦ cesaroAvg_nonneg (fun m ↦ localSup_div_nonneg g m H) X)
    (fun H ↦ Eventually.of_forall fun X ↦
      cesaroAvg_le_one (fun m ↦ localSup_div_le_one hg m H) X)

/- ## Sanity checks -/

/-- The Liouville function is 1-bounded. -/
@[category test, AMS 11]
theorem norm_liouvilleC_le (n : ℕ) : ‖liouvilleC n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [liouvilleC]
  · simp [liouvilleC, ArithmeticFunction.liouville_apply hn]

/-- For $g \equiv 1$ the local supremum is $H$ (take $\alpha = 0$). -/
@[category test, AMS 11]
theorem localSup_one (x H : ℕ) : localSup (fun _ ↦ 1) x H = H := by
  refine le_antisymm (localSup_le (fun _ ↦ by simp) x H) ?_
  have h0 : expSum (fun _ ↦ 1) x H ((0 : ℝ) : AddCircle (1 : ℝ)) = H := by
    rw [expSum_coe]
    simp [e]
  calc (H : ℝ) = ‖expSum (fun _ ↦ (1 : ℂ)) x H ((0 : ℝ) : AddCircle (1 : ℝ))‖ := by
        rw [h0]; simp
    _ ≤ localSup (fun _ ↦ 1) x H := norm_expSum_le_localSup _ x H _

/-- The conclusion of `local_fourier_uniformity` is not trivially true: it fails for
$g \equiv 1$. -/
@[category test, AMS 11]
theorem not_lfuOrd_one : ¬ LFUOrd (fun _ ↦ 1) := by
  intro h
  have h1 := h id tendsto_id (Eventually.of_forall fun X ↦ le_rfl)
  have h2 : ∀ X : ℕ, 1 ≤ X → ordAvg (fun _ ↦ 1) (id X) X = 1 := by
    intro X hX
    have hX' : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [ordAvg, id, localSup_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show 2 * X - X = X by omega]
    field_simp
  have h3 : Tendsto (fun X : ℕ ↦ ordAvg (fun _ ↦ 1) (id X) X) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun X hX ↦ (h2 X hX).symm⟩)
  exact one_ne_zero (tendsto_nhds_unique h3 h1)

/-- The conclusion of `local_fourier_uniformity.variants.log` is not trivially true: it fails
for $g \equiv 1$. -/
@[category test, AMS 11]
theorem not_lfuLog_one : ¬ LFULog (fun _ ↦ 1) := by
  rw [lfuLog_iff (fun _ ↦ by simp)]
  intro h
  obtain ⟨H, hH, hH1⟩ := ((h 1 one_pos).and (eventually_ge_atTop 1)).exists
  obtain ⟨X, hX, hX2⟩ := (hH.and (eventually_ge_atTop 2)).exists
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [localSup_one, div_self hH0, logAvg] at hX
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [div_lt_one hlog] at hX
  have h1 := log_add_one_le_sum_Icc_inv X
  have h2 : Real.log X ≤ Real.log (X + 1) :=
    Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by linarith)
  linarith

/-- The conclusion of `local_fourier_uniformity.variants.fixed_window` is not trivially true: it
fails for $g \equiv 1$. -/
@[category test, AMS 11]
theorem not_lfuOrdFixed_one : ¬ LFUOrdFixed (fun _ ↦ 1) := by
  rw [lfuOrdFixed_iff (fun _ ↦ by simp)]
  intro h
  obtain ⟨H, hH, hH1⟩ := ((h 1 one_pos).and (eventually_ge_atTop 1)).exists
  obtain ⟨X, hX, hX1⟩ := (hH.and (eventually_ge_atTop 1)).exists
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hX0 : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [localSup_one, div_self hH0, cesaroAvg, div_self hX0] at hX

/-- For $g \equiv 0$ the local supremum is $0$. -/
@[category test, AMS 11]
theorem localSup_zero (x H : ℕ) : localSup (fun _ ↦ 0) x H = 0 := by
  simp [localSup, expSum]

/-- The conclusion of `local_fourier_uniformity` is not trivially false: it holds for
$g \equiv 0$. -/
@[category test, AMS 11]
theorem lfuOrd_zero : LFUOrd (fun _ ↦ 0) := by
  intro H _ _
  simp [ordAvg, localSup_zero]

/-- The conclusion of `local_fourier_uniformity.variants.log` is not trivially false: it holds
for $g \equiv 0$. -/
@[category test, AMS 11]
theorem lfuLog_zero : LFULog (fun _ ↦ 0) := by
  simp [LFULog, logAvg, localSup_zero, limsup_const]

/-- The conclusion of `local_fourier_uniformity.variants.fixed_window` is not trivially false: it
holds for $g \equiv 0$. -/
@[category test, AMS 11]
theorem lfuOrdFixed_zero : LFUOrdFixed (fun _ ↦ 0) := by
  simp [LFUOrdFixed, cesaroAvg, localSup_zero, limsup_const]

end Arxiv.«1812.01224»
