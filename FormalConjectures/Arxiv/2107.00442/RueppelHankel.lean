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
# Conjectures and results on some generalized Rueppel sequences

*Reference:* [arXiv:2107.00442](https://arxiv.org/abs/2107.00442)
**Conjectures and results on some generalized Rueppel sequences**
by *Paul Barry*
-/

@[expose] public section

open PowerSeries

namespace Arxiv.«2107.00442»

open scoped Classical in
/-- The series $r(x^2) = \sum_{k \ge 0} x^{2(2^k - 1)}$, where $r(x) = \sum_{k \ge 0} x^{2^k - 1}$
is the generating function of the Rueppel sequence. Its constant term is $1$. -/
noncomputable def rueppelSq : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if ∃ k : ℕ, n = 2 * (2 ^ k - 1) then 1 else 0

/-- The sequence with generating function $1 - x + x^2 / r(x^2)$. -/
noncomputable def barrySeries : ℤ⟦X⟧ :=
  1 - X + X ^ 2 * PowerSeries.invOfUnit rueppelSq 1

/-- The Hankel transform $h_n = \det (a_{i+j})_{0 \le i, j \le n}$ of the sequence `a`. -/
noncomputable def hankelTransform (a : ℤ⟦X⟧) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin (n + 1) => coeff (i + j : ℕ) a).det

/--
**Conjecture 11** (Barry). The Hankel transform of the sequence with generating function
$1 - x + x^2 / r(x^2)$, taken modulo $2$, is the periodic sequence $\overline{1,0,1,1,1,1,0,1}$.
That is, it vanishes modulo $2$ exactly when $n \equiv 1$ or $6 \pmod 8$.
-/
@[category research open, AMS 5 11]
theorem hankelTransform_barrySeries_mod_two (n : ℕ) :
    (hankelTransform barrySeries n : ZMod 2) = if n % 8 = 1 ∨ n % 8 = 6 then 0 else 1 := by
  sorry

end Arxiv.«2107.00442»
