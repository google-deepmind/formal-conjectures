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
# Least integers with a prescribed number of unordered squarefree factorizations

*References:*
- [A402360](https://oeis.org/A402360)
-/

@[expose] public section

namespace OeisA402360

/-- Count factorizations in nondecreasing order with lower bound $d$ on each
factor. A nonsingleton starts with a divisor at most $\sqrt n$. Reusing that
divisor is allowed. The first argument bounds the number of factors. -/
def countFrom : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => if n = 1 then 1 else 0
  | t + 1, n, d =>
    if n = 1 then 1 else
      (if d ≤ n ∧ Squarefree n then 1 else 0) +
      ∑ k ∈ Finset.Icc d n.sqrt,
        if k ∣ n ∧ Squarefree k then countFrom t (n / k) k else 0

/-- Every factor is at least two, so $n$ steps suffice for a positive input $n$. -/
def count (n : ℕ) : ℕ := countFrom n n 2

/-- The least positive integer with exactly $m$ factorizations. -/
noncomputable def a (m : ℕ) : ℕ := sInf {n | 0 < n ∧ count n = m}

@[category API, AMS 11]
theorem term (m k : ℕ) (h : 0 < k ∧ count k = m)
    (h' : ∀ i : Fin k, 0 < i.val → count i.val ≠ m) : a m = k := by
  apply IsLeast.csInf_eq
  refine ⟨h, fun i hi ↦ le_of_not_gt fun hlt ↦ ?_⟩
  exact h' ⟨i, hlt⟩ hi.1 hi.2

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := term _ _ (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_2 : a 2 = 6 := term _ _ (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_3 : a 3 = 36 := term _ _ (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_4 : a 4 = 216 := term _ _ (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_5 : a 5 = 30 := term _ _ (by decide +kernel) (by decide +kernel)

/--
"Conjecture: a(A000110(r)) = A002110(r) for r >= 2."

The right side is positive, so equality also requires a nonempty preimage.
-/
@[category research open, AMS 11]
theorem bell_minimum (r : ℕ) (hr : 2 ≤ r) :
    a (Nat.bell r) = ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i := by
  sorry

end OeisA402360
