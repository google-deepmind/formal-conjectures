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
# Shifted Hankel determinants of Stern's diatomic sequence

*References:*
- [arXiv:2612.26228](https://arxiv.org/abs/2612.26228)
  **Nonvanishing of the Hankel determinants of Stern's diatomic sequence**
  by *Guo-Niu Han*, Conjecture 5.1.

Stern's diatomic sequence is $(s(n))_{n \geq 0} = (0, 1, 1, 2, 1, 3, 2, 3, 1, 4, \dots)$, with
$s(0) = 0$, $s(1) = 1$, $s(2n) = s(n)$ and $s(2n+1) = s(n) + s(n+1)$. Han proves that the Hankel
determinants $\det(s(i+j))_{0 \leq i,j \leq n-1}$ are nonzero for every $n \geq 2$. For the
shifted determinants $\det(s(i+j+1))_{0 \leq i,j \leq n-1}$, the value at $n = 4$ is $0$, and
the paper conjectures that this is the only vanishing one.
-/

@[expose] public section

namespace Arxiv.«2612.26228»

/-- Stern's diatomic sequence: $s(0) = 0$, $s(1) = 1$, $s(2n) = s(n)$ and
$s(2n+1) = s(n) + s(n+1)$. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
      else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
termination_by n => n
decreasing_by all_goals omega

/-- The shifted Hankel determinant $\det\bigl(s(i+j+1)\bigr)_{0 \leq i,j \leq n-1}$. -/
def shiftedHankelDet (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n => (stern (i.val + j.val + 1) : ℤ))

/-- The first terms of Stern's diatomic sequence are $0, 1, 1, 2, 1, 3, 2, 3, 1, 4$. -/
@[category test, AMS 11 15]
theorem stern_first_terms :
    (List.range 10).map stern = [0, 1, 1, 2, 1, 3, 2, 3, 1, 4] := by
  decide +kernel

/-- The shifted Hankel determinant vanishes at $n = 4$. -/
@[category test, AMS 11 15]
theorem shiftedHankelDet_four : shiftedHankelDet 4 = 0 := by
  decide +kernel

/--
**Conjecture 5.1 (Han, 2026).** Let $(s(n))_{n \geq 0}$ be Stern's diatomic sequence. For every
$n \geq 1$ with $n \neq 4$, the shifted Hankel determinant
$\det\bigl(s(i+j+1)\bigr)_{0 \leq i,j \leq n-1}$ is nonzero.
-/
@[category research open, AMS 11 15]
theorem shifted_stern_hankel_det_ne_zero :
    ∀ n : ℕ, 1 ≤ n → n ≠ 4 → shiftedHankelDet n ≠ 0 := by
  sorry

end Arxiv.«2612.26228»
