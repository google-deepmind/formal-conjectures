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
# Consecutive perfect powers with a unique prime in between

List the perfect powers $n>1$ such that there is exactly one prime strictly
between $n$ and the next perfect power. Equivalently these are the values
appearing exactly once in A378035.

*References:*
- [A378355](https://oeis.org/A378355)
- [A378035](https://oeis.org/A378035)
-/

@[expose] public section

namespace OeisA378355

/-- Test for a power with base and exponent both at least two.
The base is at most $\sqrt n$ and the exponent at most $\lfloor\log_2 n\rfloor$. -/
def Power (n : ℕ) : Prop :=
  ∃ b ∈ Finset.Icc 2 n.sqrt, ∃ k ∈ Finset.Icc 2 (Nat.log 2 n), b ^ k = n

instance (n : ℕ) : Decidable (Power n) := by unfold Power; infer_instance

/-- Membership, witnessed by the next perfect power $m$. -/
def A (n : ℕ) : Prop :=
  Power n ∧ ∃ m : ℕ, n < m ∧ Power m ∧ (∀ k ∈ Finset.Ioo n m, ¬ Power k) ∧
    ((Finset.Ioo n m).filter Nat.Prime).card = 1

@[category test, AMS 11]
theorem a_1 : A 125 := by
  refine ⟨?_, 128, ?_⟩ <;> decide +kernel

@[category test, AMS 11]
theorem a_2 : A 216 := by
  refine ⟨?_, 225, ?_⟩ <;> decide +kernel

@[category test, AMS 11]
theorem a_3 : A 243 := by
  refine ⟨?_, 256, ?_⟩ <;> decide +kernel

/--
"Is this sequence infinite? See A178700."
-/
@[category research open, question, AMS 11]
theorem infinite_singletons : Set.Infinite {n | A n} := by
  sorry

end OeisA378355
