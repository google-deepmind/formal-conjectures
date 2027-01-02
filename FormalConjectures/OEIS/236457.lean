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
# Twin primes indexed by the larger member of a twin prime pair

The sequence lists primes $p$ such that $q = p + 2$ is prime and the $q$-th prime
is the smaller member of a twin prime pair.

*References:*
- [A236457](https://oeis.org/A236457)
- [A236456](https://oeis.org/A236456)
-/

@[expose] public section

namespace OeisA236457

/-- Both $p$ and the $(p+2)$-th prime start twin prime pairs.
The first prime has index $0$ in `Nat.nth`, so the $(p+2)$-th prime has index $p+1$. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime

@[category test, AMS 11]
theorem a_3 : A 3 := by
  have h : Nat.nth Nat.Prime (3 + 1) = 11 := Nat.nth_count (show Nat.Prime 11 by decide)
  exact ⟨by decide, by decide, by rw [h]; decide⟩

@[category test, AMS 11]
theorem a_5 : A 5 := by
  have h : Nat.nth Nat.Prime (5 + 1) = 17 := Nat.nth_count (show Nat.Prime 17 by decide)
  exact ⟨by decide, by decide, by rw [h]; decide⟩

@[category test, AMS 11]
theorem a_11 : A 11 := by
  have h : Nat.nth Nat.Prime (11 + 1) = 41 := Nat.nth_count (show Nat.Prime 41 by decide)
  exact ⟨by decide, by decide, by rw [h]; decide⟩

@[category test, AMS 11]
theorem a_41 : A 41 := by
  have h : Nat.nth Nat.Prime (41 + 1) = 191 := by
    rw [show 41 + 1 = Nat.count Nat.Prime 191 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  exact ⟨by norm_num, by norm_num, by rw [h]; norm_num⟩

@[category test, AMS 11]
theorem a_107 : A 107 := by
  have h : Nat.nth Nat.Prime (107 + 1) = 599 := by
    rw [show 107 + 1 = Nat.count Nat.Prime 599 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  exact ⟨by norm_num, by norm_num, by rw [h]; norm_num⟩

/--
"According to the conjecture in A236456, this sequence should have infinitely many terms."
— Zhi-Wei Sun, [A236457].
-/
@[category research open, AMS 11]
theorem infinite : {p | A p}.Infinite := by
  sorry

end OeisA236457
