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
import Std

/-! Row 009. A discrete contradiction between the necessary reciprocal-parameter
form of a power lower bound and a sufficient family of upper-bound examples.
The external construction and the real-to-integer translation are separate. -/

namespace RuzsaTransfer

variable {W : Nat → Type} (size count : ∀ n, W n → Nat)
    (uniform : ∀ n, W n → Nat → Prop)

/-- Order is n+1. The parameters stand for c = 1/k, density 1/q and error 1/r. -/
def Lower (b : Nat) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ q : Nat, 0 < q → ∃ r : Nat, 0 < r ∧
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ A : W n,
      n+1 ≤ q * size n A → uniform n A r →
      (n+1)^2 ≤ (k * q^b) * count n A

/-- At each sufficiently large q there is one sequence. Its error tends to
zero while its density of progressions is eventually below (1/q)^(b+1). -/
def Upper (b : Nat) : Prop :=
  ∃ q₀ : Nat, ∀ q ≥ q₀, 0 < q → ∃ A : ∀ n, W n,
    (∀ n, n+1 ≤ q * size n (A n)) ∧
    (∀ r : Nat, 0 < r → ∃ t : Nat, ∀ n ≥ t, uniform n (A n) r) ∧
    (∃ u : Nat, ∀ n ≥ u, q^(b+1) * count n (A n) < (n+1)^2)

theorem incompatible {b : Nat} (h : Upper size count uniform b) :
    ¬ Lower size count uniform b := by
  rintro ⟨k, hk, low⟩
  obtain ⟨q₀, high⟩ := h
  let q := q₀ + k
  have hq : 0 < q := by unfold q; omega
  obtain ⟨A, hd, he, u, hu⟩ := high q (by unfold q; omega) hq
  obtain ⟨r, hr, n₀, hl⟩ := low q hq
  obtain ⟨t, ht⟩ := he r hr
  let n := t + u + n₀
  have L := hl n (by unfold n; omega) (A n) (hd n) (ht n (by unfold n; omega))
  have U := hu n (by unfold n; omega)
  have hc : k * q^b ≤ q^(b+1) := by
    rw [Nat.pow_succ, Nat.mul_comm (q^b)]
    exact Nat.mul_le_mul_right _ (by unfold q; omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans L (Nat.mul_le_mul_right _ hc))) U

theorem exponent100 (h : Upper size count uniform 100) :
    ¬ Lower size count uniform 100 :=
  incompatible size count uniform h

#print axioms incompatible
#print axioms exponent100

end RuzsaTransfer
