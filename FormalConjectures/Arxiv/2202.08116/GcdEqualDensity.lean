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
# A new approach to odd perfect numbers via GCDs

*Reference:* [arXiv:2202.08116](https://arxiv.org/abs/2202.08116)
**A new approach to odd perfect numbers via GCDs**
by *Jose Arnaldo Bebita Dris*
-/

@[expose] public section

open scoped ArithmeticFunction.sigma

namespace Arxiv.«2202.08116»

/--
The set of positive integers $m$ with $\gcd(m, \sigma(m^2)) = \gcd(m^2, \sigma(m^2))$.
-/
def GcdEqualSet : Set ℕ :=
  {m | 0 < m ∧ Nat.gcd m (σ 1 (m ^ 2)) = Nat.gcd (m ^ 2) (σ 1 (m ^ 2))}

/--
**Conjecture 5.1** (Dris). The set of positive integers $m$ satisfying
$\gcd(m, \sigma(m^2)) = \gcd(m^2, \sigma(m^2))$ has asymptotic density zero.
-/
@[category research open, AMS 11]
theorem gcd_equal_set_density_zero : GcdEqualSet.HasDensity 0 := by
  sorry

end Arxiv.«2202.08116»
