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
# Largest consecutive pair of smooth numbers

For the $n$th prime $p$, the term $a(n)$ is the largest positive integer $k$ for which
every prime divisor of $k(k+1)$ is at most $p$.

*References:*
- [A002072](https://oeis.org/A002072)
-/

@[expose] public section

namespace OeisA2072

/-- The adjacent integers starting at $k$ are positive and $p$-smooth. -/
def SmoothNeighbors (p k : ℕ) : Prop :=
  0 < k ∧ ∀ q ∈ (k * (k + 1)).primeFactors, q ≤ p

/-- At the first prime, the only pair is $(1,2)$. -/
@[category test, AMS 11]
theorem a_1 : IsGreatest {k : ℕ | SmoothNeighbors 2 k} 1 := by
  refine ⟨⟨by decide, fun _ h => Nat.le_of_mem_primeFactors h⟩, ?_⟩
  intro k ⟨hk, hs⟩
  by_contra! h
  have nz := (Nat.mul_pos hk (Nat.succ_pos k)).ne'
  have even_of_factor (a : ℕ) (ha : a ≠ 1) (hd : a ∣ k * (k + 1)) : 2 ∣ a := by
    have hp := Nat.minFac_prime ha
    have hm := hp.mem_primeFactors ((Nat.minFac_dvd a).trans hd) nz
    have heq := le_antisymm (hs _ hm) hp.two_le
    simpa [heq] using Nat.minFac_dvd a
  have := even_of_factor k (by omega) (dvd_mul_right k (k + 1))
  have := even_of_factor (k + 1) (by omega) (dvd_mul_left (k + 1) k)
  omega

/-- The pair $(8,9)$ is $3$-smooth. It is the largest such pair: $a(2) = 8$. -/
@[category test, AMS 11]
theorem smoothNeighbors_three_eight : SmoothNeighbors 3 8 := by
  refine ⟨by decide, fun q hq => ?_⟩
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd : q ∣ 2 ^ 3 * 3 ^ 2 := Nat.dvd_of_mem_primeFactors hq
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)).trans (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)

/-- M. F. Hasler conjectured: "a(n) < 10^n/n except for n=4."
Here $n$ is the one-based rank of $p$. We bound each admissible $k$ directly. -/
@[category research open, AMS 11]
theorem conjecture (p : ℕ) (hp : p.Prime) (hn : p.primeCounting ≠ 4)
    (k : ℕ) (hk : SmoothNeighbors p k) : p.primeCounting * k < 10 ^ p.primeCounting := by
  sorry

end OeisA2072
