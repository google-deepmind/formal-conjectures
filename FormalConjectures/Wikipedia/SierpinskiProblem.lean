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
# Sierpiński Problem

A Sierpiński number is an odd positive integer $k$ such that $k \cdot 2^n + 1$ is composite
for every natural number $n$. The integer $78557$ is known to be a Sierpiński number, but it
is an open problem whether it is the smallest one.

*References:*
- [Wikipedia/Sierpiński_number](https://en.wikipedia.org/wiki/Sierpi%C5%84ski_number)
- Sierpiński, W. (1960). "Sur un problème concernant les nombres kp^n + 1".
  Rendiconti del Circolo Matematico di Palermo. 9 (2): 167–172.
-/

@[expose] public section

namespace SierpinskiProblem

/-- A natural number is composite if it is greater than one and is not prime. -/
def IsComposite (m : ℕ) : Prop :=
  1 < m ∧ ¬ Nat.Prime m

/-- An odd positive integer `k` is a Sierpiński number if `k * 2^n + 1` is composite for
every natural number `n`. -/
def IsSierpinski (k : ℕ) : Prop :=
  Odd k ∧ 0 < k ∧ ∀ n : ℕ, IsComposite (k * 2 ^ n + 1)

@[category test, AMS 11]
theorem isComposite_four : IsComposite 4 := by
  unfold IsComposite
  norm_num

@[category test, AMS 11]
theorem not_isSierpinski_one : ¬ IsSierpinski 1 := by
  intro h
  have hcomp : IsComposite (1 * 2 ^ 1 + 1) := h.2.2 1
  have hprime : Nat.Prime (1 * 2 ^ 1 + 1) := by
    norm_num
  exact hcomp.2 hprime

/--
The Sierpiński problem: $78557$ is the smallest odd positive integer $k$ such that
$k \cdot 2^n + 1$ is composite for every $n \in \mathbb{N}$.

It is known that $78557$ itself has this property (Selfridge, 1962); whether any smaller odd
positive integer does is open.
-/
@[category research open, AMS 11]
theorem sierpinski_problem :
    IsSierpinski 78557 ∧ ∀ k : ℕ, IsSierpinski k → 78557 ≤ k := by
  sorry

end SierpinskiProblem
