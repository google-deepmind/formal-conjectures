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
# Fractional completely monotonic degrees of Stirling remainders and their derivatives

For integers $n, m \ge 0$, let $R_n(x)$ be the sign-normalized $n$-th Stirling series remainder of
$\log\Gamma(x)$, let $f_{n,m}(x) = (-1)^m R_n^{(m)}(x)$, and let
$\delta_{n,m} = \mathrm{deg}_{\mathrm{cm}}^{\infty}(f_{n,m}) - (2n + m - 2)$ be its fractional
completely monotonic degree excess on $(0, \infty)$. Krasniqi proved
$\frac{3}{\pi} \le \liminf_{n \to \infty} (2n - 1)\delta_{n,m} \le
\limsup_{n \to \infty} (2n - 1)\sup_{m \ge 0}\delta_{n,m} \le \frac{2\pi^2}{J}$, where
$J = \int_0^{2\pi} \frac{1 - \cos w}{w}\,\mathrm{d}w$, and asked in Section 6 whether
$(2n - 1)\delta_{n,m}$ converges as $n \to \infty$ for fixed $m$, what the limit is, and what the
sharp uniform asymptotic constant is across all $m \ge 0$. Both limits exist and equal the
universal constant $\frac{2\pi^2}{J}$.

*Reference:*
- [Kr26] [arxiv/2610.33699](https://arxiv.org/abs/2610.33699v1)
  **Noninteger completely monotonic degrees of Stirling remainders and their derivatives**
  by *Valmir Krasniqi* (2026), Section 6.
-/

@[expose] public section

namespace Arxiv.«2610.33699»

open Filter Set MeasureTheory
open scoped ContDiff Topology

/-- Complete monotonicity of a function on the positive real axis `(0, ∞)`. -/
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧
    ∀ (j : ℕ) (x : ℝ), 0 < x → 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j f x

/-- The completely monotonic degree of `f` on `(0, ∞)`. -/
noncomputable def degreeCM (f : ℝ → ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 ≤ ρ ∧ CompletelyMonotone (fun x => x ^ ρ * f x)}

/-- The sign-normalized `n`-th Stirling series remainder `R_n(x)` for `log Γ(x)`. -/
noncomputable def remainder (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n *
    (Real.log (Real.Gamma x) - (x - 1 / 2) * Real.log x + x -
      (1 / 2) * Real.log (2 * Real.pi) -
      ∑ k ∈ Finset.Icc 1 n,
        (bernoulli (2 * k) : ℝ) / (2 * (k : ℝ) * (2 * (k : ℝ) - 1) * x ^ (2 * k - 1)))

/-- The fractional completely monotonic degree excess `δ_{n,m}` of `(-1)^m R_n^{(m)}`. -/
noncomputable def fractionalExcess (n m : ℕ) : ℝ :=
  degreeCM (fun x => (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x) -
    (2 * (n : ℝ) + (m : ℝ) - 2)

/-- The cosine-integral constant `J = ∫_0^{2π} (1 - cos w) / w dw ≈ 2.4376533931`. -/
noncomputable def krasniqiJ : ℝ :=
  ∫ w in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos w) / w

/-- The universal scaled limit constant `2 π^2 / J ≈ 8.0976273566`. -/
noncomputable def limitConst : ℝ :=
  2 * Real.pi ^ 2 / krasniqiJ

set_option linter.style.formal_proof_palomar false in
/--
For every fixed derivative order `m : ℕ`, the scaled fractional completely monotonic degree excess
`(2n - 1) δ_{n,m}` converges as `n → ∞` to the universal `m`-independent constant
`2 π^2 / ∫_0^{2π} (1 - cos w) / w dw`, answering the second open question in Section 6 of
[arxiv/2610.33699](https://arxiv.org/abs/2610.33699v1).
-/
@[category research solved, AMS 26 33 41 44, formal_proof using lean4 at
  "https://github.com/shubhamphal/arxiv-2610-33699/blob/0d44a5fc018b71489237424f4eeac854ec6bf7bb/Arxiv261033699.lean#L4355"]
theorem scaled_fractionalExcess_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) * fractionalExcess n m)
      atTop (𝓝 limitConst) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Uniformly across all derivative orders `m ≥ 0`, `(2n - 1) sup_{m ≥ 0} δ_{n,m}` converges as
`n → ∞` to `2 π^2 / ∫_0^{2π} (1 - cos w) / w dw`, determining the exact uniform asymptotic
constant asked for in the third open question in Section 6 of
[arxiv/2610.33699](https://arxiv.org/abs/2610.33699v1).
-/
@[category research solved, AMS 26 33 41 44, formal_proof using lean4 at
  "https://github.com/shubhamphal/arxiv-2610-33699/blob/0d44a5fc018b71489237424f4eeac854ec6bf7bb/Arxiv261033699.lean#L4427"]
theorem scaled_sup_fractionalExcess_tendsto :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) * ⨆ m : ℕ, fractionalExcess n m)
      atTop (𝓝 limitConst) := by
  sorry

end Arxiv.«2610.33699»
