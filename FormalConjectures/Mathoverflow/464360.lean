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
# Mathoverflow 464360: A conjectured subsequence of carryless binary products

For a positive integer $A$, write $A = 2^v m$ with $m$ odd, and define
$A \mapsto A + \min(2^v, m)$. Starting from $A = n$ and repeating while $A < 2n$ gives $b(n)$.
The conjecture is that every odd integer $k > 1$ with $b((k-1)/2) = k$ belongs to OEIS A110978:
it is an odd nonprime having two nontrivial factors whose binary multiplication requires no
carries.

*References:*
- [mathoverflow/464360](https://mathoverflow.net/questions/464360).
- Asked by *user231922*.
- [OEIS A110978](https://oeis.org/A110978).
-/

@[expose] public section

namespace Mathoverflow464360

/-- One step of the iteration: for $A = 2^v m$ with $m$ odd, add $\min(2^v, m)$ to $A$. -/
def step (A : ℕ) : ℕ :=
  A + min (2 ^ padicValNat 2 A) (A / 2 ^ padicValNat 2 A)

/-- Iterate `step` at most `fuel` times, stopping once the current value is at least $2n$. -/
def iterate (n : ℕ) : ℕ → ℕ → ℕ
  | 0, A => A
  | fuel + 1, A => if A < 2 * n then iterate n fuel (step A) else A

/-- The value $b(n)$. Each step increases a positive value by at least one, so $n$ iterations
suffice to reach or exceed $2n$. -/
def b (n : ℕ) : ℕ := iterate n n n

/-- Binary multiplication of $x$ and $y$ requires no carries: all sums of positions of set bits
of $x$ and of $y$ are distinct. -/
def Carryless (x y : ℕ) : Prop :=
  ∀ i j i' j' : ℕ, x.testBit i = true → y.testBit j = true →
    x.testBit i' = true → y.testBit j' = true → i + j = i' + j' → i = i' ∧ j = j'

/-- Every odd integer $k > 1$ satisfying $b((k-1)/2) = k$ is an odd nonprime with a factorization
into two factors greater than one whose binary multiplication requires no carries. -/
@[category research open, AMS 11]
theorem mathoverflow_464360 : ∀ k : ℕ, 1 < k → Odd k → b ((k - 1) / 2) = k →
    ¬ k.Prime ∧ ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x * y = k ∧ Carryless x y := by
  sorry

end Mathoverflow464360
