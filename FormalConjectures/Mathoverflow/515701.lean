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
# Mathoverflow 515701: Dyadic averaging and the variance of rough integers

For a natural number $y$, let $Q_y=\prod_{p\le y}p$ and
$\delta_y=\prod_{p\le y}(1-1/p)$. Define
$$F_{H,y}(m)=\sum_{n=1}^{H}\mathbf 1_{(m+n,Q_y)=1}-H\delta_y,\qquad
M(H,y)=\frac1{Q_y}\sum_{m=0}^{Q_y-1}F_{H,y}(m)^2.$$
The question asks whether averaging over the dyadic range $[X,2X)$ recovers the full-period
variance for $y=\lfloor(\log X)^A\rfloor$ and $H=\lfloor X^\beta\rfloor$, when $A>1$ and
$0<\beta<2/(A+1)$.

*References:*
- [mathoverflow/515701](https://mathoverflow.net/questions/515701).
- Asked by [*Lauren Marton*](https://mathoverflow.net/users/600469/lauren-marton).
-/

@[expose] public section

namespace Mathoverflow515701

open Filter Asymptotics

/-- The density $\delta_y=\prod_{p\le y}(1-1/p)$ of integers with no prime factor at most $y$. -/
noncomputable def delta (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- The discrepancy between the number of $y$-rough integers in $(m,m+H]$ and its mean. -/
noncomputable def F (H y m : ℕ) : ℝ :=
  (((Finset.Icc 1 H).filter fun n => Nat.Coprime (m + n) (primorial y)).card : ℝ) -
    (H : ℝ) * delta y

/-- The full-period second moment of $F_{H,y}$. -/
noncomputable def M (H y : ℕ) : ℝ :=
  (1 / (primorial y : ℝ)) * ∑ m ∈ Finset.range (primorial y), F H y m ^ 2

/-- The average of $F_{H,y}(m)^2$ over integers $m$ with $X\le m<2X$, for
$y=\lfloor(\log X)^A\rfloor$ and $H=\lfloor X^\beta\rfloor$. -/
noncomputable def dyadicAverage (A β : ℝ) (X : ℕ) : ℝ :=
  let y := ⌊(Real.log X) ^ A⌋₊
  let H := ⌊(X : ℝ) ^ β⌋₊
  (1 / (X : ℝ)) * ∑ m ∈ Finset.Ico X (2 * X), F H y m ^ 2

/-- Is the dyadic average of $F_{H,y}^2$ asymptotic to the full-period variance as
$X\to\infty$, for every fixed $A>1$ and $0<\beta<2/(A+1)$, where
$y=\lfloor(\log X)^A\rfloor$ and $H=\lfloor X^\beta\rfloor$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515701 :
    ∀ A β : ℝ, 1 < A → 0 < β → β < 2 / (A + 1) →
      IsEquivalent atTop (dyadicAverage A β)
        (fun X : ℕ => M ⌊(X : ℝ) ^ β⌋₊ ⌊(Real.log X) ^ A⌋₊) := by
  sorry

end Mathoverflow515701
