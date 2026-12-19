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
# Kräuter's conjecture on the least positive permanent

Kräuter's conjecture is [Conjecture 36 in Cheon and Wanless's survey](
https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf).
Kräuter and Seifter proved the [divisibility bound](https://doi.org/10.1007/BF02760670).
Wanless gives attaining matrices through order twenty in [§3 of *Permanents of matrices of signed ones*](
https://users.monash.edu.au/~iwanless/papers/wangconjLAMA.pdf).

D. Ingram and A. Razborov restate Kräuter's conjecture as [Problem 3](
https://arxiv.org/html/2507.09433v1#S6) and use $\lfloor\log_2(n+1)\rfloor$ in the
[published introduction](https://doi.org/10.1016/j.laa.2026.04.027).
-/

@[expose] public section

namespace Arxiv.«2507.09433»

local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℤ

/-- Matrices whose entries are all $+1$ or $-1$. -/
def signMatrices (n : ℕ) : Set (Mat n) :=
  {A | ∀ i j, A i j = 1 ∨ A i j = -1}

/-- The positive integers attained as permanents at order $n$. -/
def positivePermanents (n : ℕ) : Set ℤ :=
  {x | 0 < x ∧ ∃ A ∈ signMatrices n, A.permanent = x}

/-- Kräuter's proposed least positive permanent at order $n$. -/
def krauterDivisor (n : ℕ) : ℤ := 2 ^ (n - Nat.log 2 (n + 1))

/-- Kräuter's conjecture. The least positive permanent of an order-$n$ sign matrix is
$2^{n-\lfloor\log_2(n+1)\rfloor}$. -/
@[category research open, AMS 5 15]
theorem krauter (n : ℕ) (hn : 0 < n) : IsLeast (positivePermanents n) (krauterDivisor n) := by
  sorry

/-- The Kräuter–Seifter divisibility bound for sign permanents of every order. -/
@[category research solved, AMS 5 15]
theorem krauter_seifter {n : ℕ} (A : Mat n) (hA : A ∈ signMatrices n) :
    krauterDivisor n ∣ A.permanent := by
  apply Matrix.two_pow_dvd_permanent_of_odd
  intro i j
  rcases hA i j with h | h <;> simp [h]

/-- Divisibility reduces the conjecture to constructing an attaining matrix. -/
@[category API, AMS 5 15]
theorem isLeast_iff_attained (n : ℕ) :
    IsLeast (positivePermanents n) (krauterDivisor n) ↔
      ∃ A ∈ signMatrices n, A.permanent = krauterDivisor n := by
  have hp : 0 < krauterDivisor n := by unfold krauterDivisor; positivity
  refine ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hp, h⟩, ?_⟩⟩
  rintro x ⟨hx, A, hA, rfl⟩
  exact Int.le_of_dvd hx (krauter_seifter A hA)

/-- In orders one through five, changing signs of diagonal entries of the all-ones matrix
gives the required positive permanent. -/
@[category research solved, AMS 5 15]
theorem krauter.variants.order_le_five (n : ℕ) (hn : 0 < n) (hle : n ≤ 5) :
    IsLeast (positivePermanents n) (krauterDivisor n) := by
  let A (k r : ℕ) : Mat k := Matrix.of fun i j ↦ if i = j ∧ i.val < r then -1 else 1
  have hA (k r) : A k r ∈ signMatrices k := by
    intro i j
    dsimp [A]
    split <;> simp
  apply (isLeast_iff_attained n).mpr
  interval_cases n
  · exact ⟨A 1 0, hA 1 0, by decide⟩
  · exact ⟨A 2 0, hA 2 0, by decide⟩
  · exact ⟨A 3 1, hA 3 1, by decide⟩
  · exact ⟨A 4 3, hA 4 3, by decide⟩
  · refine ⟨A 5 5, hA 5 5, ?_⟩
    rw [Matrix.permanent_expand_column _ 0]
    decide

end Arxiv.«2507.09433»
