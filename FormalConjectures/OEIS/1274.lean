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
# Consecutive integers with equal Euler totient

The sequence consists of the positive integers $n$ such that
$\varphi(n) = \varphi(n + 1)$, where $\varphi$ is Euler's totient function.

*References:*
- [A001274](https://oeis.org/A001274)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Section B36, pp. 138–142.
-/

@[expose] public section

namespace OeisA1274

/-- The predicate that `n` is a positive integer satisfying
$\varphi(n) = \varphi(n + 1)$. -/
def A (n : ℕ) : Prop :=
  0 < n ∧ Nat.totient n = Nat.totient (n + 1)

@[category test, AMS 11]
theorem A_1 : A 1 := by
  unfold A
  decide

@[category test, AMS 11]
theorem A_3 : A 3 := by
  unfold A
  decide

@[category test, AMS 11]
theorem A_15 : A 15 := by
  unfold A
  decide

@[category test, AMS 11]
theorem not_A_2 : ¬ A 2 := by
  unfold A
  decide

/--
There are infinitely many positive integers $n$ such that
$\varphi(n) = \varphi(n + 1)$.
-/
@[category research open, AMS 11]
theorem infinitely_many_totient_eq :
    Set.Infinite {n : ℕ | A n} := by
  sorry

end OeisA1274
