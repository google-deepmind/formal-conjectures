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

public import FormalConjectures.OEIS.«109908»
public import FormalConjecturesUtil

/-!
# Conjectures associated with A109909

$a(n)$ = number of primes of the form $k(n-k)-1$.

*References:*
- [A109909](https://oeis.org/A109909)
-/

@[expose] public section

namespace OeisA109909

/--
$a(n)$ is the number of primes of the form $k(n-k)-1$.
This counts the number of distinct prime values in the set $\{k(n-k)-1 | 1 \le k < n\}$.
-/
def a (n : ℕ) : ℕ :=
  (Finset.Ico 1 n).image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide

/-- The largest prime is positive exactly when the set of represented primes is nonempty. -/
@[category API, AMS 11]
theorem a_pos_iff_a109908_pos (n : ℕ) : 0 < a n ↔ 0 < OeisA109908.a n := by
  have hsets : ((Finset.Ico 1 n).image (fun k => k * (n - k) - 1)).filter Nat.Prime =
      ((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) - 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨k, ⟨hk, hkn⟩, rfl⟩, hp⟩
      by_cases h : k ≤ n / 2
      · exact ⟨⟨k, ⟨hk, h⟩, rfl⟩, hp⟩
      · have hsub : n - (n - k) = k := by omega
        exact ⟨⟨n - k, ⟨by omega, by omega⟩, by rw [hsub, mul_comm]⟩, hp⟩
    · rintro ⟨⟨k, ⟨hk, hkn⟩, rfl⟩, hp⟩
      exact ⟨⟨k, ⟨hk, by omega⟩, rfl⟩, hp⟩
  rw [a, OeisA109908.a, hsets, Finset.card_pos, Finset.lt_sup_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, hp, (Finset.mem_filter.mp hp).2.pos⟩
  · rintro ⟨p, hp, _⟩
    exact ⟨p, hp⟩

/--
Conjecture: $a(n) > 0$ for $n > 3$.
-/
@[category research open, AMS 11]
theorem conjecture : ∀ n > 3, a n > 0 := by
  sorry

end OeisA109909
