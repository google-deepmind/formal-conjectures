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
# The two-sided Gaussian Simes inequality

*Reference:* Xianyang Zhang, *Exact Simes inequalities for two-sided Gaussian tests*,
[§1, equation (1.1) and the question following it](https://arxiv.org/pdf/2611.02513v1#page=1).
-/

@[expose] public section

open ProbabilityTheory

namespace Arxiv.«2611.02513»

/-- The two-sided p-value $2(1 - \Phi(|z|))$, where $\Phi$ is the standard normal CDF. -/
noncomputable def twoSidedPValue (z : ℝ) : ℝ :=
  2 * (1 - cdf (gaussianReal 0 1) |z|)

/-- Simes rejects if, for some $1 \leq k \leq m$, at least $k$ p-values are at most $k\alpha/m$.
This is equivalent to the $k$-th smallest p-value being at most $k\alpha/m$, with ties counted
with multiplicity. -/
def simesRejects {m : ℕ} (α : ℝ) (p : Fin m → ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
    k ≤ (Finset.univ.filter fun i ↦ p i ≤ (k : ℝ) * α / m).card

/-- Does the Simes test on two-sided p-values from a centered Gaussian vector with unit variances
reject with probability at most $\alpha$ for every positive number of tests, every correlation
matrix (including singular ones), and every $0 < \alpha < 1$? -/
@[category research open, question, AMS 60 62]
theorem two_sided_simes :
    ∀ (m : ℕ), 0 < m → ∀ (R : Matrix (Fin m) (Fin m) ℝ),
      R.PosSemidef → (∀ i, R i i = 1) → ∀ (α : ℝ), 0 < α → α < 1 →
        multivariateGaussian 0 R {x | simesRejects α (fun i ↦ twoSidedPValue (x i))} ≤
          ENNReal.ofReal α := by
  sorry

end Arxiv.«2611.02513»
