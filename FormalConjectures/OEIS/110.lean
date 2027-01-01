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
# Bell numbers

The Bell number $B_n$ counts the partitions of a set of $n$ labeled elements into
nonempty blocks. The empty set has one partition, so $B_0=1$.

*References:*
- [A000110](https://oeis.org/A000110)
-/

@[expose] public section

namespace OeisA110

/-- The number of set partitions of $n$ labeled elements. -/
def a (n : ℕ) : ℕ := Nat.bell n

@[category test, AMS 5 11]
theorem a_0 : a 0 = 1 := Nat.bell_zero

@[category test, AMS 5 11]
theorem a_1 : a 1 = 1 := Nat.bell_one

@[category test, AMS 5 11]
theorem a_2 : a 2 = 2 := Nat.bell_two

@[category test, AMS 5 11]
theorem a_3 : a 3 = 5 := by decide +kernel

@[category test, AMS 5 11]
theorem a_4 : a 4 = 15 := by decide +kernel

@[category test, AMS 5 11]
theorem a_5 : a 5 = 52 := by decide +kernel

@[category test, AMS 5 11]
theorem a_6 : a 6 = 203 := by decide +kernel

/-- Choose the $i$ elements in the same block as a distinguished element. -/
@[category API, AMS 5 11]
theorem a_succ (n : ℕ) :
    a (n + 1) = ∑ i ∈ Finset.Iic n, n.choose i * a (n - i) :=
  Nat.bell_succ n

/-- The base restriction excludes $1=1^2$. -/
@[category test, AMS 5 11]
theorem a_0_not_perfect_power : ¬ Nat.IsPerfectPower (a 0) := by
  rw [a_0]
  decide

/-- The smallest allowed base and exponent give $2^2=4$. -/
@[category test, AMS 5 11]
theorem four_is_perfect_power : Nat.IsPerfectPower 4 :=
  ⟨2, 2, by decide, by decide, rfl⟩

/-- The first Bell number greater than one is too small to be a perfect power. -/
@[category test, AMS 5 11]
theorem a_2_not_perfect_power : ¬ Nat.IsPerfectPower (a 2) := by
  rintro ⟨x, m, hx, hm, h⟩
  have hbase : 4 ≤ x ^ 2 := pow_le_pow_left' (by omega : 2 ≤ x) 2
  have hexponent : x ^ 2 ≤ x ^ m := pow_le_pow_right' (by omega) (by omega : 2 ≤ m)
  rw [a_2] at h
  omega

/-- "Conjecture: No a(n) has the form x^m with m > 1 and x > 1." -/
@[category research open, AMS 5 11]
theorem bell_not_perfect_power : ∀ n : ℕ, ¬ Nat.IsPerfectPower (a n) := by
  sorry

end OeisA110
