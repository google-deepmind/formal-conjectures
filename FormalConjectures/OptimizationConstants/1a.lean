/-
Copyright 2025 The Formal Conjectures Authors.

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
# Tao's Optimization constant 1a / An autocorrelation constant related to Sidon sets

*References:*
- [Tao's optimization constant 1a](https://teorth.github.io/optimizationproblems/constants/1a.html)
- [M2010] Matolcsi, Máté, and Carlos Vinuesa. "Improved bounds on the supremum of autoconvolutions."
  Journal of mathematical analysis and applications 372.2 (2010): 439-447. [arXiv:0907.1379](https://arxiv.org/abs/0907.1379)
- [Y2026] Yuksekgonul, Mert et al., "Learning to Discover at Test Time," 2026, [arXiv:2601.16175](https://arxiv.org/abs/2601.16175)
- [T2026] Together AI, "EinsteinArena-new-SOTA: State-of-the-art results on open math problems,"
  2026, [GitHub](https://github.com/togethercomputer/EinsteinArena-new-SOTA)
- [PBV2026] Piterbarg, Andrei, Jai Bajaj, and Derrick Vincent. "A multi-scale arcsine lower bound
  for the Sidon autocorrelation constant $C_{1a}$," 2026,
  [GitHub](https://github.com/AndreiPiterbarg/sidon-autocorrelation)
- [Su26] Sugui, Mar Allen P., "A Kernel-Verified Rational Step-Function Upper Bound for the Sidon
  Autoconvolution Constant $C_{1a}$ in Lean 4," 2026,
  [PDF](https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/docs/sidon-c1a/sidon-c1a.pdf)
-/

@[expose] public section

open MeasureTheory Set

namespace Constant1a

/-- **Tao's Optimization constant 1a / An autocorrelation constant related to Sidon sets**:
The largest constant $C$ such that
$$\max_{-1/2 \le t \le 1/2} \int_{\mathbb{R}} f(t - x) f(x)\,dx
  \ge C \left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2$$
for all nonnegative $f \colon \mathbb{R} \to \mathbb{R}$.

The inequality is only required for square-integrable $f$. This does not change the constant
(see [M2010, §2]), and it guarantees that every autoconvolution integral exists and that the
supremum over $t$ is finite.
This number is related to the maximal size of Sidon sets in additive combinatorics. -/
@[optimization_constant "1a"]
noncomputable def C1a : ℝ :=
  sSup {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (- 1 / 4)..(1 / 4), f x) ^ 2
      ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)}}

/-- A lower bound, proven by Matolcsi-Vinuesa in [M2010]. -/
@[category research solved, AMS 5 11 26]
theorem c1a_lower_bound : 1.2748 ≤ C1a := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- An upper bound, proven by Yuksekgonul et al. in [Y2026]. Also follows from the certified
65,536-bin rational step-function bound in [Su26]. -/
@[category research solved, AMS 5 11 26,
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/fc-bridges/FcBridges/SidonC1a.lean#L531"]
theorem c1a_upper_bound : C1a ≤ 1.5029 := by
  sorry

noncomputable def mem_Ico_c1a.answer : ℝ := 161356128776814592 / 107374188298240081

set_option linter.style.formal_proof_palomar false in
/-- How can the historical Together AI comparison threshold $1.5028628587\ldots$ of [T2026]
be improved?

The step function published with [T2026] gives $1.50286285870\ldots$; the truncated figure
$1.502862$ lies below Together AI's exact ratio while still being a valid upper bound by the
witness below (and Tao's table now lists stronger bounds).

A 65,536-bin integer step function on $[-1/4, 1/4]$ gives the exact upper bound
$C_{1a} \le 161356128776814592 / 107374188298240081 \approx 1.502745970276 < 1.5028628587$;
see [Su26] and the linked Lean 4 proof. -/
@[category research solved, question value, AMS 5 11 26,
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/fc-bridges/FcBridges/SidonC1a.lean#L525"]
theorem mem_Ico_c1a : mem_Ico_c1a.answer ∈ Set.Ico C1a 1.5028628587 := by
  sorry

def mem_Ioc_c1a.answer : ℝ := sorry

/-- How can the best known lower bound $1.292$ of [PBV2026] be improved? -/
@[category research open, question value, AMS 5 11 26]
theorem mem_Ioc_c1a : mem_Ioc_c1a.answer ∈ Set.Ioc 1.292 C1a := by
  sorry

def c1a_eq.answer : ℝ := sorry

/-- What is the exact value of the constant? -/
@[category research open, question value, AMS 5 11 26]
theorem c1a_eq : C1a = c1a_eq.answer := by
  sorry

-- TODO: Formalise relationship to Sidon sets.
-- TODO: State results from https://arxiv.org/abs/2602.07292

end Constant1a
