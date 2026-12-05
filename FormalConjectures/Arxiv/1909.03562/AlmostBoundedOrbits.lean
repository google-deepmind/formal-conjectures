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
public import FormalConjecturesForMathlib.Data.Set.Density
public import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Almost All Orbits of the Collatz Map Attain Almost Bounded Values

Tao (2019/2022) proved that for every function $f : \mathbb{N} \to \mathbb{R}$ diverging to
$+\infty$, almost all positive integers $n$ (in logarithmic density) have a Collatz iterate
strictly below $f(n)$. Upgrading logarithmic density to ordinary natural (asymptotic) density
for arbitrary diverging $f$ remains open.

*References:*
- [arxiv/1909.03562](https://arxiv.org/abs/1909.03562)
  **Almost all orbits of the Collatz map attain almost bounded values** by *Terence Tao*,
  Forum of Mathematics, Pi **10** (2022), e12 (Theorem 1.3 and Remark 1.4).
-/

@[expose] public section

namespace Arxiv.«1909.03562».AlmostBoundedOrbits

/--
Tao (2019/2022), Theorem 1.3: for every function $f : \mathbb{N} \to \mathbb{R}$ with
$\lim_{n \to \infty} f(n) = +\infty$, the exceptional set of positive integers $n$ whose entire
Collatz orbit stays at or above $f(n)$ has logarithmic density zero.
-/
@[category research solved, AMS 11 37]
theorem tao_almost_all_collatz_log_density_zero
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Set.HasLogDensity
      {n : ℕ | 0 < n ∧ ∀ t : ℕ, f n ≤ (CollatzConjecture.collatzStep^[t] n : ℝ)} 0 := by
  sorry

/--
Natural-density analogue of Tao's theorem (Remark 1.4): for every function
$f : \mathbb{N} \to \mathbb{R}$ with $\lim_{n \to \infty} f(n) = +\infty$, the set of positive
integers $n$ whose entire Collatz orbit stays at or above $f(n)$ has natural density zero.
-/
@[category research open, AMS 11 37]
theorem natural_density_tao_collatz
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Set.HasDensity
      {n : ℕ | 0 < n ∧ ∀ t : ℕ, f n ≤ (CollatzConjecture.collatzStep^[t] n : ℝ)} 0 := by
  sorry

end Arxiv.«1909.03562».AlmostBoundedOrbits
