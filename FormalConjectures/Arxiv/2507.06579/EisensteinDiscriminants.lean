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
# Stevenhagen's conjecture on Eisenstein discriminants

We use the odd-integer criterion in Lemma 1.1 and the relative density formulation
preceding Conjecture 1.2 in Breuer and Punch.

*References:*
- F. Breuer and J. Punch, [Quadratic units and cubic fields](https://arxiv.org/abs/2507.06579v2),
  pp. 1–2.
- [Forgotten open questions](https://hexagonmath.org/pdf/2612.07480v1#page=10), question 4.
-/

@[expose] public section

namespace Arxiv.«2507.06579»

/-- Positive squarefree discriminants congruent to $5$ modulo $8$. -/
def admissible : Set ℕ :=
  {d | 0 < d ∧ Squarefree d ∧ d % 8 = 5}

/-- Discriminants for which $x^2 - dy^2 = 4$ has no solution in odd integers. -/
def eisenstein : Set ℕ :=
  {d ∈ admissible | ¬ ∃ x y : ℤ, Odd x ∧ Odd y ∧ x ^ 2 - (d : ℤ) * y ^ 2 = 4}

@[category test, AMS 11]
theorem five_not_mem : 5 ∉ eisenstein := by
  intro h
  exact h.2 ⟨3, 1, ⟨1, by decide⟩, ⟨0, by decide⟩, by decide⟩

@[category test, AMS 11]
theorem nine_not_admissible : 9 ∉ admissible := by
  intro h
  exact (by decide : ¬ ((9 : ℕ) % 8 = 5)) h.2.2

/-- Among positive squarefree $d \equiv 5 \pmod 8$, the proportion for which
$x^2 - dy^2 = 4$ has no solution in odd integers tends to $1/3$. -/
@[category research open, AMS 11]
theorem stevenhagen : eisenstein.HasDensity (1 / 3) admissible := by
  sorry

end Arxiv.«2507.06579»
