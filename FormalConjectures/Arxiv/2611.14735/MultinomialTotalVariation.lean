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
# Multinomial Discrete Total Variation: Global Mode Localization, Cyclic Monotonicity, and Conjecture 7.7

Let $(X_1, \dots, X_n) \sim \operatorname{Mult}(N; 1/n, \dots, 1/n)$ be a uniform multinomial
random vector with $N$ balls in $n$ bins. The open-chain (linear) and cyclic discrete total
variation statistics are
$$d(X) = \sum_{i=1}^{n-1} |X_{i+1} - X_i|, \qquad
  d_c(X) = \sum_{i=1}^{n} |X_{i+1} - X_i| \quad (X_{n+1} := X_1),$$
with scaled dispersions $\sigma^2(n, N) := \operatorname{Var}(d(X)) / N$ and
$\sigma_c^2(n, N) := \operatorname{Var}(d_c(X)) / N$.

Banić and Elezović highlight two open global problems in Part 5 (`arXiv:2611.14735`, §§1, 3.2, 4, 6):
1. **Global mode localization (`linear_dtv_mode_localization`):** unconditionally proving that any
   exact global maximizer $n_{\mathrm{mod}}(N)$ of $n \mapsto \sigma^2(n, N)$ satisfies
   $n_{\mathrm{mod}}(N)^2 / N \to K_0 := \frac{12(5\pi + 12\sqrt{3} - 30)}{8\sqrt{3} - 9}$.
2. **Global fixed-$N$ cyclic monotonicity (`cyclic_dtv_dispersion_eventually_decreasing`):**
   unconditionally proving that for all sufficiently large $N$, $n \mapsto \sigma_c^2(n, N)$ is
   strictly decreasing on $n \ge 3$.

The second-order variance formulas in both Part 2 (`arXiv:2610.17046`, Theorem 7.6) and Part 5
(`arXiv:2611.14735`, Theorem 3.10, Proposition 4.2, Remarks 3.11 and 4.3) — including the
sub-leading mode correction $C_{1/2}$ to `linear_dtv_mode_localization` — depend on the adjacent
triangular-lattice constant $a_\triangle = \frac{1}{32} - \frac{4\sqrt{3}}{243}$ posed as
**Conjecture 7.7** (`conj:atriangle`) in Part 2. The exact solved companion statements below match
verbatim the Mathlib definitions and targets of `PALOMAR-2026-12-03-000002`.

*References:*
- Nikola Banić and Neven Elezović, *Discrete total variation under the multinomial, Part 5:
  cyclic total variation*, [arXiv:2611.14735](https://arxiv.org/abs/2611.14735) (2026),
  Proposition 3.7, Remark 3.8, Theorem 3.10, Theorem 4.1, Proposition 4.2, Remark 4.3, Section 6.
- Nikola Banić and Neven Elezović, *Discrete total variation under the multinomial, Part 2:
  variance under the uniform null*, [arXiv:2610.17046](https://arxiv.org/abs/2610.17046) (2026),
  Section 7.2, Lemma 7.3, Definition 7.4, Theorem 7.6, Conjecture 7.7.
- Alexander S. Donahue, *Proof of Conjecture 7.7 on the Second-Order Variance Constant of
  Multinomial Discrete Total Variation*,
  [Palomar PALOMAR-2026-12-03-000002](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000002&version=1)
  (2026).
-/

@[expose] public section

open scoped BigOperators
open Real Filter Topology Finset

namespace Arxiv.«2611.14735»

/-! ### Uniform multinomial discrete total variation dispersions -/

/-- Bin count $X_i$ of a ball-to-bin assignment $\omega : \operatorname{Fin} N \to \operatorname{Fin} n$. -/
def binCount {n N : ℕ} (ω : Fin N → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => ω j = i)).card

/-- Open-chain (linear) discrete total variation $d(X) = \sum_{i=1}^{n-1} |X_{i+1} - X_i|$. -/
noncomputable def linearDTV {n N : ℕ} (ω : Fin N → Fin n) : ℝ :=
  ∑ i : Fin (n - 1),
    |(binCount ω ⟨i.1 + 1, by omega⟩ : ℝ) - (binCount ω ⟨i.1, by omega⟩ : ℝ)|

/-- Cyclic discrete total variation $d_c(X) = \sum_{i=1}^{n} |X_{i+1} - X_i|$ (with $X_{n+1} = X_1$). -/
noncomputable def cyclicDTV {n N : ℕ} (ω : Fin N → Fin n) : ℝ :=
  ∑ i : Fin n,
    |(binCount ω ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)⟩ : ℝ) -
      (binCount ω i : ℝ)|

/-- Exact expectation $\mathbb{E}[d(X)]$ under the uniform multinomial law $\operatorname{Mult}(N; 1/n, \dots, 1/n)$. -/
noncomputable def linearDTVMean (n N : ℕ) : ℝ :=
  ((n : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Fin n, linearDTV ω

/-- Exact scaled linear variance $\sigma^2(n, N) = \operatorname{Var}(d(X)) / N$ under the uniform multinomial law. -/
noncomputable def linearDTVDispersion (n N : ℕ) : ℝ :=
  (((n : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Fin n, (linearDTV ω - linearDTVMean n N) ^ 2) / (N : ℝ)

/-- Exact expectation $\mathbb{E}[d_c(X)]$ under the uniform multinomial law. -/
noncomputable def cyclicDTVMean (n N : ℕ) : ℝ :=
  ((n : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Fin n, cyclicDTV ω

/-- Exact scaled cyclic variance $\sigma_c^2(n, N) = \operatorname{Var}(d_c(X)) / N$ under the uniform multinomial law. -/
noncomputable def cyclicDTVDispersion (n N : ℕ) : ℝ :=
  (((n : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Fin n, (cyclicDTV ω - cyclicDTVMean n N) ^ 2) / (N : ℝ)

/-- Asymptotic traveling-ridge mode constant
$K_0 = \frac{12(5\pi + 12\sqrt{3} - 30)}{8\sqrt{3} - 9} \approx 16.0429066509$. -/
noncomputable def ridgeModeConstant : ℝ :=
  12 * (5 * Real.pi + 12 * Real.sqrt 3 - 30) / (8 * Real.sqrt 3 - 9)

/-! ### Open global problems (`arXiv:2611.14735`) -/

/--
**Global mode localization for linear multinomial discrete total variation (`arXiv:2611.14735`,
Theorem 4.1 & Section 6):**
For every sequence $n_{\mathrm{mod}}(N) \ge 2$ that globally maximizes the uniform multinomial
linear dispersion $n \mapsto \sigma^2(n, N) = \operatorname{Var}(d(X)) / N$ over $n \ge 2$ for
each $N \ge 2$, the rescaled mode satisfies
$$\lim_{N \to \infty} \frac{n_{\mathrm{mod}}(N)^2}{N} = K_0 :=
  \frac{12(5\pi + 12\sqrt{3} - 30)}{8\sqrt{3} - 9}.$$
Theorem 4.1 of `arXiv:2611.14735` proves this limit conditionally on ridge localization (that
$n_{\mathrm{mod}}(N) / \sqrt{N}$ stays in a compact subset of $(0, \infty)$); proving
unconditionally that the exact global integer maximizer cannot escape the ridge window remains open.
-/
@[category research open, AMS 60 62]
theorem linear_dtv_mode_localization (nMod : ℕ → ℕ)
    (hmax : ∀ N ≥ 2, 2 ≤ nMod N ∧ ∀ n ≥ 2, linearDTVDispersion n N ≤ linearDTVDispersion (nMod N) N) :
    Tendsto (fun N : ℕ => ((nMod N : ℝ) ^ 2) / (N : ℝ)) atTop (𝓝 ridgeModeConstant) := by
  sorry

/--
**Global fixed-$N$ monotonicity of the cyclic multinomial discrete total variation dispersion
(`arXiv:2611.14735`, Section 1, Proposition 3.7, Remark 3.8 & Section 6):**
For all sufficiently large sample sizes $N$, the exact uniform multinomial cyclic dispersion
$n \mapsto \sigma_c^2(n, N) = \operatorname{Var}(d_c(X)) / N$ is strictly decreasing on $n \ge 3$.
Proposition 3.7 establishes this on ranges with $\max \mathcal{R}_N = o(N)$ assuming uniform
adjacent-increment remainder control; the unconditional global fixed-$N$ theorem remains open.
Small sample sizes $N \in \{2, 4, 8, 10\}$ exhibit $\sigma_c^2(3, N) < \sigma_c^2(4, N)$ due to
small-$N$ residue parity oscillations, so the quantifier is eventually in $N$.
-/
@[category research open, AMS 60 62]
theorem cyclic_dtv_dispersion_eventually_decreasing :
    ∀ᶠ N : ℕ in atTop, ∀ n ≥ 3, cyclicDTVDispersion (n + 1) N < cyclicDTVDispersion n N := by
  sorry

/-! ### Solved adjacent second-order constant (`arXiv:2610.17046` Conjecture 7.7 & Lemma 7.3)

The definitions and statements below match verbatim `MultinomialTV.ComparatorTarget` in
`PALOMAR-2026-12-03-000002`. In `arXiv:2611.14735`, `aTriangle` and `gamma2` are the sole
conditional constants entering Theorem 3.10 ($\gamma_c(n)$) and Proposition 4.2 (the sub-leading
correction $C_{1/2}$ to `linear_dtv_mode_localization`). -/

/-- Exact nested-sum expectation $h_{\mathrm{adj}}(L) = \mathbb{E}[|X_2 - X_1|\,|X_3 - X_2|]$
under $(X_1, X_2, X_3) \sim \operatorname{Mult}(L; 1/3, 1/3, 1/3)$. -/
noncomputable def hAdj (L : ℕ) : ℝ :=
  (3 : ℝ)⁻¹ ^ L *
    ∑ x1 ∈ Finset.range (L + 1), ∑ x2 ∈ Finset.range (L - x1 + 1),
      ((L.factorial : ℝ) /
          ((x1.factorial : ℝ) * (x2.factorial : ℝ) * ((L - x1 - x2).factorial : ℝ))) *
        |(x2 : ℝ) - (x1 : ℝ)| * |((L - x1 - x2 : ℕ) : ℝ) - (x2 : ℝ)|

/-- Linear slope $c_L = \frac{2\sqrt{3}}{3\pi} + \frac{1}{9}$. -/
noncomputable def cL : ℝ := 2 * Real.sqrt 3 / (3 * Real.pi) + 1 / 9

/-- Constant offset $a_* = -\frac{2\sqrt{3}}{9\pi}$. -/
noncomputable def aStar : ℝ := -(2 * Real.sqrt 3 / (9 * Real.pi))

/-- Residue-class $1/L$ limit $b_r = \lim_{L \to \infty,\; L \equiv r \pmod 3} L (h_{\mathrm{adj}}(L) - c_L L - a_*)$. -/
noncomputable def bRes (r : ℕ) : ℝ :=
  limUnder atTop (fun q : ℕ =>
    ((3 * q + r : ℕ) : ℝ) * (hAdj (3 * q + r) - cL * ((3 * q + r : ℕ) : ℝ) - aStar))

/-- Mean residue constant $d_0 = (b_0 + b_1 + b_2) / 3$. -/
noncomputable def d0 : ℝ := (bRes 0 + bRes 1 + bRes 2) / 3

/-- Adjacent triangular-lattice second-order constant $a_\triangle = \frac{1}{32} + \frac{\pi}{9}(b_0 + b_1 + b_2)$. -/
noncomputable def aTriangle : ℝ := 1 / 32 + Real.pi / 9 * (bRes 0 + bRes 1 + bRes 2)

/-- Leading quadratic coefficient $\gamma_2 = \frac{64 a_\triangle - 3}{32\pi}$ of $\gamma(n)$ and $\gamma_c(n)$. -/
noncomputable def gamma2 : ℝ := (64 * aTriangle - 3) / (32 * Real.pi)

/--
**Solved Conjecture 7.7 (`conj:atriangle`, `arXiv:2610.17046` & `arXiv:2611.14735` Thm. 3.10 / Prop. 4.2):**
Evaluates the adjacent triangular-lattice constant $a_\triangle = \frac{1}{32} - \frac{4\sqrt{3}}{243}$,
leading quadratic variance coefficient $\gamma_2 = -\frac{1}{32\pi} - \frac{8\sqrt{3}}{243\pi}$,
residue average $d_0 = -\frac{4\sqrt{3}}{81\pi}$, residue limits $b_0 = \frac{32\sqrt{3}}{81\pi}$
and $b_1 = b_2 = -\frac{22\sqrt{3}}{81\pi}$, and cosine representation
$b_r = d_0 + \frac{4\sqrt{3}}{9\pi}\cos(\frac{2\pi r}{3})$ for $r \in \{0, 1, 2\}$.
Matches verbatim `MultinomialTV.ComparatorTarget.target_conjecture_7_7` in `PALOMAR-2026-12-03-000002`.
-/
@[category research solved, AMS 60 62, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000002&version=1"]
theorem conjecture_7_7 :
    aTriangle = 1 / 32 - 4 * Real.sqrt 3 / 243 ∧
    gamma2 = -(1 / (32 * Real.pi)) - 8 * Real.sqrt 3 / (243 * Real.pi) ∧
    d0 = -(4 * Real.sqrt 3 / (81 * Real.pi)) ∧
    bRes 0 = 32 * Real.sqrt 3 / (81 * Real.pi) ∧
    bRes 1 = -(22 * Real.sqrt 3 / (81 * Real.pi)) ∧
    bRes 2 = -(22 * Real.sqrt 3 / (81 * Real.pi)) ∧
    (∀ r ∈ ({0, 1, 2} : Finset ℕ),
      bRes r = d0 + 4 * Real.sqrt 3 / (9 * Real.pi) * Real.cos (2 * Real.pi * (r : ℝ) / 3)) := by
  sorry

/--
**Solved Lemma 7.3 residue class $L \equiv 0 \pmod 3$ (`arXiv:2610.17046` §7.2):**
Matches verbatim `MultinomialTV.ComparatorTarget.target_tendsto_hAdj_mod0` in `PALOMAR-2026-12-03-000002`.
-/
@[category research solved, AMS 60 62, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000002&version=1"]
theorem tendsto_hAdj_mod0 :
    Tendsto (fun q : ℕ =>
      ((3 * q + 0 : ℕ) : ℝ) * (hAdj (3 * q + 0) - cL * ((3 * q + 0 : ℕ) : ℝ) - aStar))
      atTop (𝓝 (32 * Real.sqrt 3 / (81 * Real.pi))) := by
  sorry

/--
**Solved Lemma 7.3 residue class $L \equiv 1 \pmod 3$ (`arXiv:2610.17046` §7.2):**
Matches verbatim `MultinomialTV.ComparatorTarget.target_tendsto_hAdj_mod1` in `PALOMAR-2026-12-03-000002`.
-/
@[category research solved, AMS 60 62, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000002&version=1"]
theorem tendsto_hAdj_mod1 :
    Tendsto (fun q : ℕ =>
      ((3 * q + 1 : ℕ) : ℝ) * (hAdj (3 * q + 1) - cL * ((3 * q + 1 : ℕ) : ℝ) - aStar))
      atTop (𝓝 (-(22 * Real.sqrt 3 / (81 * Real.pi)))) := by
  sorry

/--
**Solved Lemma 7.3 residue class $L \equiv 2 \pmod 3$ (`arXiv:2610.17046` §7.2):**
Matches verbatim `MultinomialTV.ComparatorTarget.target_tendsto_hAdj_mod2` in `PALOMAR-2026-12-03-000002`.
-/
@[category research solved, AMS 60 62, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000002&version=1"]
theorem tendsto_hAdj_mod2 :
    Tendsto (fun q : ℕ =>
      ((3 * q + 2 : ℕ) : ℝ) * (hAdj (3 * q + 2) - cL * ((3 * q + 2 : ℕ) : ℝ) - aStar))
      atTop (𝓝 (-(22 * Real.sqrt 3 / (81 * Real.pi)))) := by
  sorry

/--
**Solved quantitative $O(L^{-2})$ remainder of Lemma 7.3 (`arXiv:2610.17046` §7.2):**
Matches verbatim `MultinomialTV.ComparatorTarget.target_lemma_7_3_O_inv_sq` in `PALOMAR-2026-12-03-000002`.
-/
@[category research solved, AMS 60 62, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000002&version=1"]
theorem lemma_7_3_O_inv_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      |hAdj L - cL * (L : ℝ) - aStar - bRes (L % 3) / (L : ℝ)| ≤ C / (L : ℝ) ^ 2 := by
  sorry

/-! ### Definition sanity tests -/

@[category test, AMS 60]
theorem hAdj_zero : hAdj 0 = 0 := by
  simp [hAdj]

@[category test, AMS 60]
theorem hAdj_one : hAdj 1 = 1 / 3 := by
  simp [hAdj, Finset.sum_range_succ]

@[category test, AMS 60]
theorem linearDTV_two_one (ω : Fin 1 → Fin 2) : linearDTV ω = 1 := by
  unfold linearDTV binCount
  have h : ω 0 = 0 ∨ ω 0 = 1 := Fin.eq_zero_or_eq_succ (ω 0) |>.imp id (fun ⟨j, hj⟩ => by
    have : j = 0 := Subsingleton.elim j 0; subst this; exact hj)
  rcases h with h0 | h1
  · simp [Finset.univ_unique, Finset.filter_singleton, h0]
  · simp [Finset.univ_unique, Finset.filter_singleton, h1]

@[category test, AMS 60]
theorem linearDTVMean_two_one : linearDTVMean 2 1 = 1 := by
  simp [linearDTVMean, linearDTV_two_one]

@[category test, AMS 60]
theorem linearDTVDispersion_two_one : linearDTVDispersion 2 1 = 0 := by
  simp [linearDTVDispersion, linearDTVMean_two_one, linearDTV_two_one]

@[category test, AMS 60]
theorem cyclicDTV_two_one (ω : Fin 1 → Fin 2) : cyclicDTV ω = 2 := by
  unfold cyclicDTV binCount
  have h : ω 0 = 0 ∨ ω 0 = 1 := Fin.eq_zero_or_eq_succ (ω 0) |>.imp id (fun ⟨j, hj⟩ => by
    have : j = 0 := Subsingleton.elim j 0; subst this; exact hj)
  rcases h with h0 | h1
  · simp [Fin.sum_univ_two, Finset.univ_unique, Finset.filter_singleton, h0]
    norm_num
  · simp [Fin.sum_univ_two, Finset.univ_unique, Finset.filter_singleton, h1]
    norm_num

@[category test, AMS 60]
theorem cyclicDTVMean_two_one : cyclicDTVMean 2 1 = 2 := by
  simp [cyclicDTVMean, cyclicDTV_two_one]

@[category test, AMS 60]
theorem cyclicDTVDispersion_two_one : cyclicDTVDispersion 2 1 = 0 := by
  simp [cyclicDTVDispersion, cyclicDTVMean_two_one, cyclicDTV_two_one]

end Arxiv.«2611.14735»
