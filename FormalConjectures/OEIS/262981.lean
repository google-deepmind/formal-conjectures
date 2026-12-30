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
# OEIS A262981

Let $f(k)$ be the least positive integer having exactly $k$ divisors.
A number $k$ is in the sequence if $k$ divides $f(k)$.
It is conjectured that if $k$ is in the sequence, then $f(k)$ is also
in the sequence.

*References:*
- [OEIS A262981](https://oeis.org/A262981)
-/

@[expose] public section

namespace OeisA262981

/-- The smallest positive integer having exactly $k$ divisors. -/
noncomputable def f (k : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m.divisors.card = k}

/-- A positive integer $k$ is in the sequence if $k$ divides $f(k)$. -/
def InS (k : ℕ) : Prop :=
  0 < k ∧ k ∣ f k

/--
Conjecture: If $k$ is in the sequence A262981, then $f(k)$ is also in the sequence.
That is, if $k$ divides the smallest number with $k$ divisors, then $f(k)$
divides the smallest number with $f(k)$ divisors.
-/
@[category research open, AMS 11]
theorem conjecture_inS_f_inS :
    ∀ k : ℕ, InS k → InS (f k) := by
  sorry

end OeisA262981
