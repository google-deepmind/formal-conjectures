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
# Simultaneous primality of $\pi(m)$ and $\pi(m^2)$

Let $\pi(x)$ count the primes at most $x$. For $n \ge 1$, the sequence counts integers
$m$ in $(n,2n)$ for which both $\pi(m)$ and $\pi(m^2)$ are prime. The integer $m$ may
be composite.

*References:*
- [A237657](https://oeis.org/A237657)
- [A000720](https://oeis.org/A000720)
- Z.-W. Sun, [Problems on combinatorial properties of primes](https://arxiv.org/abs/1402.6641),
  Conjecture 2.15(i).
-/

@[expose] public section

namespace OeisA237657

/-- The integers $n < m < 2n$ at which both prime counts are prime. -/
def witnesses (n : ℕ) : Finset ℕ :=
  (Finset.Ioo n (2 * n)).filter fun m =>
    (Nat.primeCounting m).Prime ∧ (Nat.primeCounting (m ^ 2)).Prime

/-- The number of such integers $m$. -/
def a (n : ℕ) : ℕ := (witnesses n).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide

@[category test, AMS 11]
theorem a_8 : a 8 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide

/-- The composite integer $6$ gives $\pi(6) = 3$ and $\pi(36) = 11$. -/
@[category test, AMS 11]
theorem witnesses_four : witnesses 4 = {6} := by decide

/-- The first interval covered by the conjecture contains exactly one witness. -/
@[category test, AMS 11]
theorem witnesses_nine : witnesses 9 = {17} := by decide +kernel

/-- The open interval $(n,2n)$ contains at most $n-1$ natural numbers. -/
@[category API, AMS 11]
theorem a_le (n : ℕ) : a n ≤ n - 1 := by
  calc
    a n ≤ (Finset.Ioo n (2 * n)).card := Finset.card_filter_le _ _
    _ = n - 1 := by rw [Nat.card_Ioo]; omega

/-- "Conjecture: (i) a(n) > 0 for all n > 8." -/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 8 < n) : 0 < a n := by
  sorry

end OeisA237657
