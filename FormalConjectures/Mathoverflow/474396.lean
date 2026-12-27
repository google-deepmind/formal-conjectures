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
# MathOverflow 474396: Infinitely many coprime solutions of $F(x, y) = k\, h(x, y)^2 z^2$

Let $F(x, y)$ be a squarefree homogeneous polynomial of degree $4$ with integer coefficients, let
$h(x, y) = a_1 x + a_2 y$ be a linear form with $\gcd(F, h) = 1$, and let $k$ be an integer. The
projective curve $F(x, y) - k\, h(x, y)^2 z^2 = 0$ over $\mathbb{Q}$ has genus one.

The question asks whether there are choices of $F$, $h$ and $k$ such that the equation has
infinitely many integer solutions $(x, y)$ with $\gcd(x, y) = 1$. The post also mentions the weaker
condition that $\gcd(x, y)$ is bounded; this file states the coprime version. The asker suspects
that such choices exist.

*References:*
- [MathOverflow 474396](https://mathoverflow.net/questions/474396).
-/

@[expose] public section

open MvPolynomial

namespace Mathoverflow474396

/--
Are there a squarefree homogeneous polynomial $F \in \mathbb{Z}[x, y]$ of degree $4$, a nonzero
linear form $h$ with $\gcd(F, h) = 1$, and an integer $k$, such that
$F(x, y) = k\, h(x, y)^2 z^2$ has infinitely many integer solutions $(x, y)$ with
$\gcd(x, y) = 1$ for which some integer $z$ satisfies the equation?
-/
@[category research open, question, AMS 11 14]
theorem mathoverflow_474396 :
    ∃ (F h : MvPolynomial (Fin 2) ℤ) (k : ℤ),
      F.IsHomogeneous 4 ∧ Squarefree F ∧ h.IsHomogeneous 1 ∧ h ≠ 0 ∧ IsRelPrime F h ∧
      {xy : ℤ × ℤ | Int.gcd xy.1 xy.2 = 1 ∧
        ∃ z : ℤ, eval ![xy.1, xy.2] F =
          k * (eval ![xy.1, xy.2] h) ^ 2 * z ^ 2}.Infinite := by
  sorry

end Mathoverflow474396
