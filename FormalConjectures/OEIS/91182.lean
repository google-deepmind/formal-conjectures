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
# Twin primes on either side of a product

For $n \ge 1$, count the ways to write $n=x+y$ with $x \ge y > 0$ such that
$xy-1$ and $xy+1$ are both prime. Equal summands are allowed.

*References:*
- [A091182](https://oeis.org/A091182)
- [A090695](https://oeis.org/A090695)
-/

@[expose] public section

namespace OeisA91182

/-- Count the smaller parts $1 \le y \le \lfloor n/2\rfloor$ with $(n-y)y\pm1$ both prime.
The empty interval gives $a(0)=0$. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n / 2)).filter fun y =>
    let t := (n - y) * y
    (t - 1).Prime ∧ (t + 1).Prime).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide +kernel

/-- The equal split $4=2+2$ gives the twin primes $3,5$. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 0 := by decide +kernel

/-- Only $8=6+2$ contributes. -/
@[category test, AMS 11]
theorem a_8 : a 8 = 1 := by decide +kernel

/-- The two splits are $11=9+2$ and $11=6+5$. -/
@[category test, AMS 11]
theorem a_11 : a 11 = 2 := by decide +kernel

/-- The count is positive precisely when a split with $x \ge y > 0$ yields twin primes. -/
@[category API, AMS 11]
theorem a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ x y : ℕ, n = x + y ∧ 0 < y ∧ y ≤ x ∧
      (x * y - 1).Prime ∧ (x * y + 1).Prime := by
  rw [a, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hy, hyn⟩, h⟩
    exact ⟨n - y, y, by omega, by omega, by omega, h⟩
  · rintro ⟨x, y, rfl, hy, hyx, h⟩
    exact ⟨y, ⟨by omega, by omega⟩, by simpa only [Nat.add_sub_cancel] using h⟩

/-- The first integer above the conjectured cutoff has the split $3121=3120+1$. -/
@[category test, AMS 11]
theorem a_3121 : 0 < a 3121 := by
  rw [a_pos_iff]
  exact ⟨3120, 1, by norm_num⟩

/-- "Conjecture: a(n) > 0 for all n > 3120." -/
@[category research open, AMS 11]
theorem product_between_twin_primes : ∀ n : ℕ, 3120 < n → 0 < a n := by
  sorry

end OeisA91182
