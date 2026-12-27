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
# Mathoverflow 338748: Crossing numbers of modular inversion permutations

Zhi-Wei Sun conjectured that for every prime $p>5$, the crossing number of the permutation of
$\{1,\ldots,p-1\}$ sending each $k$ to its inverse modulo $p$ is not divisible by $p$.

*References:*
- [mathoverflow/338748](https://mathoverflow.net/questions/338748).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow338748

/-- The representative in $\{1,\ldots,p-1\}$ of the inverse of $k$ modulo $p$. -/
def modularInverse (p k : ℕ) : ℕ :=
  ((k : ZMod p)⁻¹).val

/-- The number of pairs $\{i,j\}$ with $1\le i<j\le p-1$ such that
$i<j\le\sigma(i)<\sigma(j)$ or $\sigma(i)<\sigma(j)<i<j$, where $\sigma(k)$ is the inverse of
$k$ modulo $p$. -/
def inversionCrossingNumber (p : ℕ) : ℕ :=
  (((Finset.Ico 1 p) ×ˢ (Finset.Ico 1 p)).filter fun ij =>
    (ij.1 < ij.2 ∧ ij.2 ≤ modularInverse p ij.1 ∧
      modularInverse p ij.1 < modularInverse p ij.2) ∨
    (modularInverse p ij.1 < modularInverse p ij.2 ∧
      modularInverse p ij.2 < ij.1 ∧ ij.1 < ij.2)).card

/-- Sun's conjecture: for every prime $p>5$, the crossing number of the modular inversion
permutation of $\{1,\ldots,p-1\}$ is not divisible by $p$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_338748 :
    ∀ p : ℕ, p.Prime → 5 < p → ¬ p ∣ inversionCrossingNumber p := by
  sorry

end Mathoverflow338748
