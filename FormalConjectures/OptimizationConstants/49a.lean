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
# Tao's Optimization Constant 49a / Erdős–Szemerédi 3-sunflower-free capacity

*References:*
- [Tao's Optimization Constant 49a](https://teorth.github.io/optimizationproblems/constants/49a.html)
- [ES1978] Erdős, P. and Szemerédi, E., *Combinatorial properties of systems of sets*,
  J. Combin. Theory Ser. A 24 (1978), 308--313.
  [DOI](https://doi.org/10.1016/0097-3165(78)90060-2)
- [NS2017] Naslund, E. and Sawin, W. F., *Upper bounds for sunflower-free sets*,
  Forum Math. Sigma 5 (2017), e15. [arXiv:1606.09575](https://arxiv.org/abs/1606.09575)
- [Syl2026] Sylla, *A pendant chain for the 3-sunflower-free capacity*.
  [GitHub](https://github.com/xSyllaa/sunflower-pendant-chain)
-/

@[expose] public section

open Filter

namespace Constant49

/-- $f(n)$ is the maximum size of a family of subsets of $\{1, \dots, n\}$ that contains no
3-sunflower, that is, no three distinct members whose pairwise intersections coincide. -/
noncomputable def sunflowerFreeMax (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Set (Fin n)),
    (∀ S ⊆ (F : Set (Set (Fin n))), S.ncard = 3 → ¬ IsSunflower S) ∧ F.card = k}

/-- **Tao's Optimization Constant 49a / Erdős–Szemerédi 3-sunflower-free capacity**:
$$C_{49} = \lim_{n \to \infty} f(n)^{1/n},$$
the exponential growth rate of the largest sunflower-free family in $2^{[n]}$.

The limit exists because $f(m + n) \ge f(m)f(n)$: the family of unions $A \cup B$ with
$A$ and $B$ ranging over two sunflower-free families is again sunflower-free. Hence the
constant also equals the displayed `limsup`. -/
@[optimization_constant "49a"]
noncomputable def C49 : ℝ :=
  limsup (fun n : ℕ => (sunflowerFreeMax n : ℝ) ^ (1 / (n : ℝ))) atTop

/-- The lower bound of Sylla [Syl2026]: $C_{49} \ge 1.5678015$, obtained by chaining
19-point base families built from the 75-set and 121-set constructions. -/
@[category research solved, AMS 5]
theorem c49_lower_bound : (1.5678015 : ℝ) ≤ C49 := by
  sorry

/-- The upper bound of Naslund and Sawin [NS2017]: $C_{49} \le 3/2^{2/3}$, where
$3/2^{2/3} \approx 1.8898815748$. -/
@[category research solved, AMS 5]
theorem c49_upper_bound : C49 ≤ 3 / 2 ^ ((2 : ℝ) / 3) := by
  sorry

def c49_eq.answer : ℝ := sorry

/-- What is the exact value of the Erdős–Szemerédi 3-sunflower-free capacity? Erdős and
Szemerédi [ES1978] conjectured that it is less than $2$, which was proved by Naslund and
Sawin [NS2017]; the exact value is not known. -/
@[category research open, question value, AMS 5]
theorem c49_eq : C49 = c49_eq.answer := by
  sorry

end Constant49
