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
# The type-2 constant of tensors

Problem 16 of Randomstrasse 101 bounds the expected injective norm of a Gaussian combination
of symmetric tensors.

*References:*
- [Randomstrasse 101, Problem 16](https://randomstrasse101.math.ethz.ch/posts/tensor-concentration/).
- [Randomstrasse101: Open Problems of 2025](https://arxiv.org/abs/2603.29571).
-/

@[expose] public section

noncomputable section

namespace TensorTypeTwo

open MeasureTheory ProbabilityTheory

/-- The evaluation $\langle T, x^{\otimes r} \rangle$ of an order-$r$ tensor. -/
def evaluate {d r : ℕ} (T : (Fin r → Fin d) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin r → Fin d, T k * ∏ j : Fin r, x (k j)

/-- The symmetric injective $\ell_p$ norm
$\|T\|_{\mathcal I_p} = \max_{\|x\|_p \le 1} |\langle T, x^{\otimes r} \rangle|$. -/
def injectiveNorm {d r : ℕ} (p : ℝ) (T : (Fin r → Fin d) → ℝ) : ℝ :=
  sSup {y : ℝ | ∃ x : Fin d → ℝ,
    (∑ j, |x j| ^ p) ^ (1 / p) ≤ 1 ∧ y = |evaluate T x|}

/-- A tensor is symmetric if its entries are invariant under permuting the indices. -/
def IsSymmetric {d r : ℕ} (T : (Fin r → Fin d) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (k : Fin r → Fin d), T (k ∘ σ) = T k

/--
**Randomstrasse 101, Conjecture 16.** For every $p \ge 2$ and every order $r$, and for
symmetric tensors $T_1, \dots, T_n \in (\mathbb R^d)^{\otimes r}$, independent standard
Gaussian random variables $g_i$ satisfy
$$\mathbb E \left\|\sum_{i=1}^n g_i T_i\right\|_{\mathcal I_p}
\le \widetilde O_{r,p}\left(d^{1/2-1/p}
\sqrt{\sum_{i=1}^n \|T_i\|_{\mathcal I_p}^2}\right).$$
The hidden factors are a constant depending only on $r$ and $p$ and a polylogarithmic factor
in $d$ and $n$.
-/
@[category research open, AMS 15 46 60]
theorem tensor_type_two :
    ∀ (p : ℝ), 2 ≤ p → ∀ r : ℕ, 1 ≤ r →
      ∃ (C : ℝ) (K : ℕ), 0 < C ∧
        ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
          ∀ T : Fin n → (Fin r → Fin d) → ℝ, (∀ i, IsSymmetric (T i)) →
            (∫ g : Fin n → ℝ, injectiveNorm p (fun k => ∑ i, g i * T i k)
              ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ≤
              C * (1 + Real.log ((d : ℝ) + n + 1)) ^ K *
                (d : ℝ) ^ (1 / 2 - 1 / p) *
                Real.sqrt (∑ i, injectiveNorm p (T i) ^ 2) := by
  sorry

end TensorTypeTwo
