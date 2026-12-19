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
# Sums of a twin prime and a cousin prime

The sequence counts ordered pairs $(p,q)$ of primes with $p+q=2n$ such that $p$ has a
prime at distance $2$ and $q$ has a prime at distance $4$. Either neighbor may be on
either side. For instance, $6=3+3$ uses $5$ and $7$ as the two neighbors.

*References:*
- [A401368](https://oeis.org/A401368)
- [A001097](https://oeis.org/A001097)
- [A023200](https://oeis.org/A023200)
- [A046132](https://oeis.org/A046132)
-/

@[expose] public section

namespace OeisA401368

/-- The prime $p$ has a prime at distance $d$. When $p < d$, the lower candidate
truncates to $0$, which is nonprime. -/
def HasPrimeNeighbor (p d : ℕ) : Prop :=
  p.Prime ∧ ((p - d).Prime ∨ (p + d).Prime)

instance (p d : ℕ) : Decidable (HasPrimeNeighbor p d) :=
  inferInstanceAs (Decidable (p.Prime ∧ ((p - d).Prime ∨ (p + d).Prime)))

/-- The possible twin prime summands $p$ for which $2n-p$ is a cousin prime. -/
def twinSummands (n : ℕ) : Finset ℕ :=
  (Finset.range (2 * n)).filter fun p =>
    HasPrimeNeighbor p 2 ∧ HasPrimeNeighbor (2 * n - p) 4

/-- The number of representations of $2n$, counted by their first summand. -/
def a (n : ℕ) : ℕ := (twinSummands n).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide

@[category test, AMS 11]
theorem a_15 : a 15 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide

@[category test, AMS 11]
theorem equal_summands : twinSummands 3 = {3} := by decide

/-- Both $13+17$ and $17+13$ contribute to the count for $30$. -/
@[category test, AMS 11]
theorem twin_summands_fifteen :
    twinSummands 15 = {7, 11, 13, 17, 19} := by decide +kernel

/-- A prime with no cousin and a composite with prime neighbors are both excluded. -/
@[category test, AMS 11]
theorem excluded_summands : ¬ HasPrimeNeighbor 5 4 ∧ ¬ HasPrimeNeighbor 9 2 := by decide

/-- The first summand determines the second in every representation. -/
@[category API, AMS 11]
theorem mem_twin_summands {p n : ℕ} :
    p ∈ twinSummands n ↔
      ∃ q : ℕ, p + q = 2 * n ∧ HasPrimeNeighbor p 2 ∧ HasPrimeNeighbor q 4 := by
  rw [twinSummands, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨2 * n - p, by omega, h⟩
  · rintro ⟨q, hsum, hp, hq⟩
    have hpos : 0 < q := hq.1.pos
    exact ⟨by omega, hp, by rwa [show 2 * n - p = q by omega]⟩

/--
"Conjecture: a(n) > 0 for all n > 2, i.e., every even number greater than 4 is the sum
of a twin prime and a cousin prime."
-/
@[category research open, AMS 11]
theorem twin_cousin_sum (n : ℕ) (hn : 2 < n) : 0 < a n := by
  sorry

end OeisA401368
