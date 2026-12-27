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
# Totients between twin primes

For $n \ge 1$, count the integers $0 < k < n/2$ for which the totient of $k(n-k)$
lies halfway between two primes. The equal split is excluded.

*References:*
- [A237531](https://oeis.org/A237531)
- [A000010](https://oeis.org/A000010)
-/

@[expose] public section

namespace OeisA237531

/-- Count the smaller parts $k$ through $\lfloor(n-1)/2\rfloor$ with $\varphi(k(n-k))\pm1$
both prime. The empty interval gives $a(0)=0$. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 ((n - 1) / 2)).filter fun k =>
    let t := (k * (n - k)).totient
    (t - 1).Prime ∧ (t + 1).Prime).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by decide +kernel

/-- Both $k=1$ and $k=2$ work. The strict inequality excludes $k=3$. -/
@[category test, AMS 11]
theorem a_6 : a 6 = 2 := by decide +kernel

/-- The largest allowed $k=3$ contributes alongside $k=2$. -/
@[category test, AMS 11]
theorem a_7 : a 7 = 2 := by decide +kernel

/-- The split $12=3+9$ gives $\varphi(27)=18$ between $17$ and $19$. -/
@[category test, AMS 11]
theorem a_12 : a 12 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_19 : a 19 = 1 := by decide +kernel

/-- The integer interval expresses the strict bound $0 < k < n/2$ for both parities of $n$. -/
@[category API, AMS 11]
theorem a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧
      ((k * (n - k)).totient - 1).Prime ∧ ((k * (n - k)).totient + 1).Prime := by
  rw [a, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨hk, hkn⟩, h⟩
    exact ⟨k, by omega, by omega, h⟩
  · rintro ⟨k, hk, hkn, h⟩
    exact ⟨k, ⟨by omega, by omega⟩, h⟩

/-- "Conjecture: a(n) > 0 for all n > 5." -/
@[category research open, AMS 11]
theorem totient_between_twin_primes : ∀ n : ℕ, 5 < n → 0 < a n := by
  sorry

end OeisA237531
