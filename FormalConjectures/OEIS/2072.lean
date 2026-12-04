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

/-- Powers of three modulo 80 cycle through $1, 3, 9, 27$. -/
@[category API, AMS 11]
lemma three_pow_mod (d : ℕ) :
    3 ^ d % 80 = 1 ∨ 3 ^ d % 80 = 3 ∨ 3 ^ d % 80 = 9 ∨ 3 ^ d % 80 = 27 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Powers of two from $2^4$ on cycle through $16, 32, 64, 48$ modulo 80. -/
@[category API, AMS 11]
lemma two_pow_mod (a : ℕ) :
    2 ^ (a + 4) % 80 = 16 ∨ 2 ^ (a + 4) % 80 = 32 ∨ 2 ^ (a + 4) % 80 = 64 ∨
      2 ^ (a + 4) % 80 = 48 := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 from by ring, pow_succ]
    omega

/-- A positive integer whose prime factors are at most $3$ has the form $2^a 3^b$. -/
@[category API, AMS 11]
lemma exists_two_pow_mul_three_pow (m : ℕ) (hm : m ≠ 0)
    (h : ∀ q ∈ m.primeFactors, q ≤ 3) : ∃ a b, m = 2 ^ a * 3 ^ b := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · have hp := Nat.minFac_prime h1
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        exact hm hk
      have hlt : k < m := by
        have h2 := hp.two_le
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        calc k < m.minFac * k := by nlinarith
          _ = m := hk.symm
      obtain ⟨a, b, hab⟩ := ih k hlt hk0 (fun q hq => h q (by
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1, hk ▸ Dvd.dvd.mul_left hq.2.1 _, hm⟩))
      have hle := h _ (hp.mem_primeFactors (Nat.minFac_dvd m) hm)
      have h23 : m.minFac = 2 ∨ m.minFac = 3 := by
        have h2 := hp.two_le
        omega
      rcases h23 with h2 | h3
      · refine ⟨a + 1, b, ?_⟩
        rw [hk, h2, hab]; ring
      · refine ⟨a, b + 1, ?_⟩
        rw [hk, h3, hab]; ring

/-- At the second prime, the largest pair is $(8,9)$. -/
@[category test, AMS 11]
theorem a_2 : IsGreatest {k : ℕ | SmoothNeighbors 3 k} 8 := by
  refine ⟨⟨by decide, fun q hq => ?_⟩, ?_⟩
  · have hp := Nat.prime_of_mem_primeFactors hq
    have hd : q ∣ 2 ^ 3 * 3 ^ 2 := Nat.dvd_of_mem_primeFactors hq
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)).trans (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
  intro k ⟨hk, hs⟩
  have nz : k * (k + 1) ≠ 0 := (Nat.mul_pos hk (Nat.succ_pos k)).ne'
  obtain ⟨a, b, hab⟩ := exists_two_pow_mul_three_pow k hk.ne' (fun q hq => hs q (by
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hq.1, hq.2.1.mul_right _, nz⟩))
  obtain ⟨c, d, hcd⟩ := exists_two_pow_mul_three_pow (k + 1) (by omega) (fun q hq => hs q (by
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hq.1, hq.2.1.mul_left _, nz⟩))
  have h2' : a = 0 ∨ c = 0 := by
    by_contra hcon
    push Not at hcon
    have e1 : 2 ∣ k := hab ▸ Dvd.dvd.mul_right (dvd_pow_self 2 hcon.1) _
    have e2 : 2 ∣ k + 1 := hcd ▸ Dvd.dvd.mul_right (dvd_pow_self 2 hcon.2) _
    omega
  have h3' : b = 0 ∨ d = 0 := by
    by_contra hcon
    push Not at hcon
    have e1 : 3 ∣ k := hab ▸ Dvd.dvd.mul_left (dvd_pow_self 3 hcon.1) _
    have e2 : 3 ∣ k + 1 := hcd ▸ Dvd.dvd.mul_left (dvd_pow_self 3 hcon.2) _
    omega
  rcases h2' with rfl | rfl <;> rcases h3' with rfl | rfl
  · simp at hab
    omega
  · simp only [pow_zero, one_mul, mul_one] at hab hcd
    have hb := three_pow_mod b
    by_cases hc : c < 4
    · have h3pos : 0 < 3 ^ b := by positivity
      interval_cases c <;> simp at hcd <;> omega
    · obtain ⟨e, rfl⟩ : ∃ e, c = e + 4 := ⟨c - 4, by omega⟩
      have := two_pow_mod e
      omega
  · simp only [pow_zero, one_mul, mul_one] at hab hcd
    have hd := three_pow_mod d
    by_cases ha : a < 4
    · interval_cases a <;> simp at hab <;> omega
    · obtain ⟨e, rfl⟩ : ∃ e, a = e + 4 := ⟨a - 4, by omega⟩
      have := two_pow_mod e
      omega
  · simp at hcd
    omega

/-- M. F. Hasler conjectured: "a(n) < 10^n/n except for n=4."
Here $n$ is the one-based rank of $p$. We bound each admissible $k$ directly. -/
@[category research open, AMS 11]
theorem conjecture (p : ℕ) (hp : p.Prime) (hn : p.primeCounting ≠ 4)
    (k : ℕ) (hk : SmoothNeighbors p k) : p.primeCounting * k < 10 ^ p.primeCounting := by
  sorry

end OeisA2072
