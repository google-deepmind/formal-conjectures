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
# Representation functions with prescribed rates of growth

Fix $h \ge 2$ and positive integers $b_1, \dots, b_h$ with $\gcd(b_1, \dots, b_h) = 1$. For
$A \subseteq \mathbb{Z}_{\ge 0}$ let $r_{A,h}(n)$ be the number of solutions
$(k_1, \dots, k_h) \in A^h$ of $b_1 k_1 + \dots + b_h k_h = n$. A probabilistic heuristic (a random
set with expected representation count $(1 - \varepsilon) \log n$ has $r(n) = 0$ infinitely often
almost surely) suggests that if $r_{A,h}(n) > 0$ for all large $n$, then
$\limsup_{n \to \infty} r_{A,h}(n) / \log n \ge 1$. This would strengthen the Erdős–Turán
conjecture that $r_{A,h}$ is unbounded for every additive basis $A$ of order $h$.

*Reference:*
[Representation functions with prescribed rates of growth](https://arxiv.org/abs/2405.01530)

**Representation functions with prescribed rates of growth**
by *Christian Táfula*
-/

@[expose] public section

open Filter

namespace Arxiv.«2405.01530»

/-- `repCount b A n` is the number of solutions `(k₁, …, k_h) ∈ Aʰ` of
`b₁ k₁ + ⋯ + b_h k_h = n`. -/
noncomputable def repCount {h : ℕ} (b : Fin h → ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  {k : Fin h → ℕ | (∀ i, k i ∈ A) ∧ ∑ i, b i * k i = n}.ncard

/-- **Conjecture 1.6**: if `repCount b A n > 0` for all large `n`, then
`limsup repCount b A n / log n ≥ 1`. Stated without `limsup`: for every `c < 1`, the inequality
`c * log n < repCount b A n` holds for infinitely many `n`. -/
@[category research open, AMS 11]
theorem limsup_repCount_ge_one (h : ℕ) (hh : 2 ≤ h) (b : Fin h → ℕ) (hb : ∀ i, 0 < b i)
    (hgcd : Finset.univ.gcd b = 1) (A : Set ℕ) (hA : ∀ᶠ n in atTop, 0 < repCount b A n)
    (c : ℝ) (hc : c < 1) :
    ∃ᶠ n : ℕ in atTop, c * Real.log n < (repCount b A n : ℝ) := by
  sorry

end Arxiv.«2405.01530»
