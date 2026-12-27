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
public import FormalConjectures.Wikipedia.RamanujanTau

/-!
# Mathoverflow 484846: Coefficients of the modular $j$-function as perfect powers

Write $j(q)=q^{-1}+\sum_{n\ge 0}c(n)q^n$ for the modular $j$-function. Equivalently,
$q\,j(q)=E_4(q)^3/\prod_{n\ge 1}(1-q^n)^{24}$, where
$E_4(q)=1+240\sum_{n\ge 1}\sigma_3(n)q^n$. Zhi-Wei Sun conjectured that no coefficient $c(n)$ is a
perfect power. The log-concavity and related inequalities in the same question are not included.

*References:*
- [mathoverflow/484846](https://mathoverflow.net/questions/484846).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A000521](https://oeis.org/A000521).
- [Z. Li, Inequalities for coefficients of $j$](https://arxiv.org/abs/2506.19292).
-/

@[expose] public section

namespace Mathoverflow484846

open PowerSeries PowerSeries.WithPiTopology

/-- The Euler product $\prod_{n\ge 1}(1-q^n)^{24}$. -/
noncomputable def etaProduct : PowerSeries ℤ := ∏' (n : ℕ+), (1 - X ^ (n : ℕ)) ^ 24

/-- The Eisenstein series $E_4(q)=1+240\sum_{n\ge 1}\sigma_3(n)q^n$. -/
def E4 : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

/-- The coefficient $c(n)$ of $q^n$ in the modular $j$-function, for $n\ge 0$. Since
$q\,j(q)=1+\sum_{n\ge 0}c(n)q^{n+1}$, this is the coefficient of $q^{n+1}$ in
$E_4(q)^3/\prod_{n\ge 1}(1-q^n)^{24}$. -/
noncomputable def c (n : ℕ) : ℤ :=
  PowerSeries.coeff (n + 1) (E4 ^ 3 * PowerSeries.invOfUnit etaProduct 1)

/-- Conjecture 1: for every $n\ge 0$, $c(n)$ is not a perfect power $k^e$ with integers
$k,e\ge 2$. -/
@[category research open, AMS 11]
theorem mathoverflow_484846 :
    ∀ n : ℕ, ¬ ∃ k e : ℕ, 2 ≤ k ∧ 2 ≤ e ∧ c n = (k : ℤ) ^ e := by
  sorry

/-- Question 1: is $c(n)$ never a square, for $n\ge 0$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_484846.variants.squares :
    ∀ n : ℕ, ¬ ∃ k : ℤ, c n = k ^ 2 := by
  sorry

end Mathoverflow484846
