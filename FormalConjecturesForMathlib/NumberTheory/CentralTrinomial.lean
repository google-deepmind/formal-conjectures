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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Central trinomial coefficients

The central trinomial coefficient is the coefficient of $x^n$ in $(1+x+x^2)^n$.
This file defines it by the equivalent binomial sum.

*References:*
- [OEIS A002426](https://oeis.org/A002426).
-/

@[expose] public section

/-- The central trinomial coefficient
$\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \binom{2k}{k}$, which is the coefficient of
$x^n$ in $(1+x+x^2)^n$. -/
def Nat.centralTrinomial (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k
