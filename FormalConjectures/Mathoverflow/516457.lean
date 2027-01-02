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
# Mathoverflow 516457

Write $T(p, b)$ for the power tower of height $b \ge 1$ with base $p$. For an integer
$r > 1$, let $d_b(p, r)$ be the largest nonnegative integer $j$ such that
$T(p, b+1) \equiv T(p, b) \pmod{r^j}$. A prime $p$ is *restless* for $r$ if the differences
$d_{b+1}(p, r) - d_b(p, r)$ are not eventually constant. For each nonsquarefree $r$, let $m(r)$
be the smallest restless prime. Is $m(r) \ne 5$ for every nonsquarefree integer $r > 1$?

*References:*
- [mathoverflow/516457](https://mathoverflow.net/questions/516457), asked by user
  [*Marco Ripà*](https://mathoverflow.net/users/481829/marco-rip%c3%a0).
-/

@[expose] public section

namespace Mathoverflow516457

/-- The power tower of height $h$ with base $p$, evaluated from the top.
Height $0$ is defined to be $1$. -/
def tetration (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => p ^ tetration p h

/-- The largest $j \ge 0$ such that $r^j$ divides the difference between the power towers of
heights $b + 1$ and $b$ with base $p$. -/
noncomputable def d (b p r : ℕ) : ℕ :=
  sSup {j : ℕ | r ^ j ∣ tetration p (b + 1) - tetration p b}

/-- The base $p$ is restless for the radix $r$ if the successive differences of $d_b(p, r)$,
for $b \ge 1$, are not eventually constant. The differences are taken in $\mathbb{Z}$. -/
def IsRestless (p r : ℕ) : Prop :=
  ¬ ∃ (c : ℤ) (B : ℕ), ∀ b : ℕ, 1 ≤ b → B ≤ b →
    (d (b + 1) p r : ℤ) - (d b p r : ℤ) = c

/-- Is it true that, for every nonsquarefree integer $r > 1$, the prime $5$ is not the smallest
restless prime for $r$? The prime $5$ is the smallest restless prime exactly when $5$ is restless
and neither $2$ nor $3$ is restless. -/
@[category research open, question, AMS 11]
theorem mathoverflow_516457 :
    ∀ r : ℕ, 1 < r → ¬ Squarefree r →
      ¬ (IsRestless 5 r ∧ ¬ IsRestless 2 r ∧ ¬ IsRestless 3 r) := by
  sorry

end Mathoverflow516457
