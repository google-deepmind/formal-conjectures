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
# Mathoverflow 269814: Even integers as sums of two totients

Let $\varphi$ be Euler's totient function. Erdős asked whether every positive even integer is the
sum of two values $\varphi(x)$ and $\varphi(y)$, where $x$ and $y$ are positive integers.
Since $\varphi(p) = p - 1$ for prime $p$, this is a relaxation of Goldbach's conjecture.

*References:*
- [mathoverflow/269814](https://mathoverflow.net/questions/269814).
- [Gu04] R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004.
- [OEIS A281687](https://oeis.org/A281687).
-/

@[expose] public section

namespace Mathoverflow269814

/-- Is every positive even integer the sum of $\varphi(x)$ and $\varphi(y)$ for positive
integers $x$ and $y$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_269814 :
    ∀ n : ℕ, 0 < n → Even n →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = Nat.totient x + Nat.totient y := by
  sorry

/-- The integer $2$ is the sum $\varphi(1) + \varphi(1)$. -/
@[category test, AMS 11]
theorem mathoverflow_269814.test_two :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2 = Nat.totient x + Nat.totient y := by
  exact ⟨1, 1, by decide, by decide, by decide⟩

end Mathoverflow269814
