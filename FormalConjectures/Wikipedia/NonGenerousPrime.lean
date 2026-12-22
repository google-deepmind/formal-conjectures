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
# Non-generous primes

The *least positive primitive root* modulo $m$ is the smallest positive integer $g$ that is a
primitive root modulo $m$. If $g$ is a primitive root modulo $p^2$, then $g$ is also a primitive
root modulo $p$, so the least positive primitive root modulo $p^2$ is at least the least positive
primitive root modulo $p$. A prime $p$ is called *non-generous* if the two are different, i.e. if
the least positive primitive root modulo $p$ fails to be a primitive root modulo $p^2$.

Only three non-generous primes are known: $2$, $40487$ and $6692367337$ (Paszkiewicz, 2009).
It is not known whether there are any others.

*References:*
- [Wikipedia, List of prime numbers: Non-generous primes](https://en.wikipedia.org/wiki/List_of_prime_numbers#Non-generous_primes)
- [OEIS A055578](https://oeis.org/A055578)
- A. Paszkiewicz, *A new prime $p$ for which the least primitive root (mod $p$) and the least
  primitive root (mod $p^2$) are not equal*, Math. Comp. 78 (2009), 1193–1195.
-/

@[expose] public section

namespace NonGenerousPrime

/-- `g` is a primitive root modulo `m` if its multiplicative order modulo `m` is `φ(m)`. -/
def IsPrimitiveRootMod (g m : ℕ) : Prop := orderOf (g : ZMod m) = m.totient

/-- The least positive primitive root modulo `m`. -/
noncomputable def leastPrimitiveRoot (m : ℕ) : ℕ := sInf {g : ℕ | 0 < g ∧ IsPrimitiveRootMod g m}

/-- If `x ^ n = 1` and `x ^ (n / q) ≠ 1` for every prime `q` dividing `n`, then `x` has order `n`. -/
@[category textbook, AMS 11]
private lemma orderOf_eq_of_forall_prime {G : Type*} [Monoid G] {x : G} {n : ℕ} (hn : 0 < n)
    (h1 : x ^ n = 1) (h2 : ∀ q ∈ n.primeFactors, x ^ (n / q) ≠ 1) : orderOf x = n := by
  have hdvd : orderOf x ∣ n := orderOf_dvd_iff_pow_eq_one.2 h1
  by_contra hne
  have hpos : 0 < orderOf x := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0] at hdvd
    exact hn.ne' (Nat.eq_zero_of_zero_dvd hdvd))
  have hlt : orderOf x < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne
  have hk : 1 < n / orderOf x := by
    have h1' := Nat.div_mul_cancel hdvd
    by_contra hc
    have : n / orderOf x ≤ 1 := by omega
    have : n ≤ orderOf x := by nlinarith
    omega
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hqn : q ∣ n := hqk.trans (Nat.div_dvd_of_dvd hdvd)
  have hdo : orderOf x ∣ n / q := by
    obtain ⟨c, hc⟩ := hqk
    refine ⟨c, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [Nat.mul_div_cancel' hqn]
    calc n = n / orderOf x * orderOf x := (Nat.div_mul_cancel hdvd).symm
      _ = q * c * orderOf x := by rw [hc]
      _ = q * (orderOf x * c) := by ring
  exact h2 q (Nat.mem_primeFactors.2 ⟨hq, hqn, hn.ne'⟩)
    (orderOf_dvd_iff_pow_eq_one.1 hdo)


/-- A power is `1` in `ZMod m` exactly when it is congruent to `1` modulo `m`. -/
@[category textbook, AMS 11]
private lemma pow_zmod_eq_one_iff_modEq {g m k : ℕ} (hm : m ≠ 0) :
    (g : ZMod m) ^ k = 1 ↔ g ^ k ≡ 1 [MOD m] := by
  have : NeZero m := ⟨hm⟩
  rw [← Nat.cast_pow, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]

/-- Criterion for being a primitive root modulo `m > 1`: `g ^ φ(m) ≡ 1 (mod m)` but `g ^ (φ(m) / q) ≢ 1 (mod m)` for every prime `q` dividing `φ(m)`. -/
@[category textbook, AMS 11]
private lemma isPrimitiveRootMod_iff {g m : ℕ} (hm : 1 < m) :
    IsPrimitiveRootMod g m ↔
      g ^ m.totient ≡ 1 [MOD m] ∧ ∀ q ∈ m.totient.primeFactors, ¬ g ^ (m.totient / q) ≡ 1 [MOD m] := by
  have hm0 : m ≠ 0 := by omega
  have ht : 0 < m.totient := Nat.totient_pos.2 (by omega)
  constructor
  · intro h
    unfold IsPrimitiveRootMod at h
    refine ⟨(pow_zmod_eq_one_iff_modEq hm0).1 ?_, fun q hq hc => ?_⟩
    · rw [← h]; exact pow_orderOf_eq_one _
    · have hpow := (pow_zmod_eq_one_iff_modEq hm0).2 hc
      have hd : orderOf (g : ZMod m) ∣ m.totient / q := orderOf_dvd_iff_pow_eq_one.2 hpow
      rw [h] at hd
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hlt : m.totient / q < m.totient := Nat.div_lt_self ht hq'.one_lt
      have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd ht hqd) hq'.pos) hd
      omega
  · rintro ⟨h1, h2⟩
    refine orderOf_eq_of_forall_prime ht ((pow_zmod_eq_one_iff_modEq hm0).2 h1) fun q hq => ?_
    intro hc
    exact h2 q hq ((pow_zmod_eq_one_iff_modEq hm0).1 hc)

/-- Any positive primitive root modulo `m` is an upper bound for the least one. -/
@[category textbook, AMS 11]
private lemma leastPrimitiveRoot_le {g m : ℕ} (hg : 0 < g) (h : IsPrimitiveRootMod g m) :
    leastPrimitiveRoot m ≤ g :=
  Nat.sInf_le ⟨hg, h⟩

/-- If a positive primitive root modulo `m` exists, the least one is positive and is a primitive root. -/
@[category textbook, AMS 11]
private lemma leastPrimitiveRoot_spec {m : ℕ} (hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g m) :
    0 < leastPrimitiveRoot m ∧ IsPrimitiveRootMod (leastPrimitiveRoot m) m :=
  Nat.sInf_mem hex

/-- If no positive `g < k` is a primitive root modulo `m`, then `k` is a lower bound for the least one. -/
@[category textbook, AMS 11]
private lemma le_leastPrimitiveRoot {m : ℕ} (hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g m) {k : ℕ}
    (hk : ∀ g, 0 < g → g < k → ¬ IsPrimitiveRootMod g m) : k ≤ leastPrimitiveRoot m := by
  by_contra hc
  have := leastPrimitiveRoot_spec hex
  exact hk _ this.1 (by omega) this.2

/-- A prime $p$ is *non-generous* if the least positive primitive root modulo $p$ is not a
primitive root modulo $p^2$. -/
def IsNonGenerousPrime (p : ℕ) : Prop :=
  p.Prime ∧ leastPrimitiveRoot p ≠ leastPrimitiveRoot (p ^ 2)

/--
**Non-generous primes.** Only three non-generous primes are known: $2$, $40487$ and
$6692367337$. Are there any others?
-/
@[category research open, AMS 11]
theorem exists_other_nonGenerousPrime :
    ∃ p : ℕ, IsNonGenerousPrime p ∧ p ∉ ({2, 40487, 6692367337} : Set ℕ) := by
  sorry

/-- The least positive primitive root modulo $2$ is $1$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_2 : leastPrimitiveRoot 2 = 1 := by
  have h : IsPrimitiveRootMod 1 2 := by
    rw [isPrimitiveRootMod_iff (by norm_num)]
    refine ⟨by decide, fun q hq => ?_⟩
    have ht : (2 : ℕ).totient = 1 := by decide
    rw [ht] at hq
    simp at hq
  have hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g 2 := ⟨1, by norm_num, h⟩
  exact le_antisymm (leastPrimitiveRoot_le (by norm_num) h) (le_leastPrimitiveRoot hex (by intro g hg hlt; omega))

/-- The least positive primitive root modulo $3$ is $2$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_3 : leastPrimitiveRoot 3 = 2 := by
  have ht : (3 : ℕ).totient = 2 := by decide
  have hpf : (2 : ℕ).primeFactors = {2} := by decide +kernel
  have h : IsPrimitiveRootMod 2 3 := by
    rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf]
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [Finset.mem_singleton] at hq; subst hq; decide
  have hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g 3 := ⟨2, by norm_num, h⟩
  refine le_antisymm (leastPrimitiveRoot_le (by norm_num) h) (le_leastPrimitiveRoot hex ?_)
  intro a ha hlt hpa
  rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf] at hpa
  interval_cases a
  all_goals (revert hpa; decide)

/-- The least positive primitive root modulo $4$ is $3$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_4 : leastPrimitiveRoot 4 = 3 := by
  have ht : (4 : ℕ).totient = 2 := by decide
  have hpf : (2 : ℕ).primeFactors = {2} := by decide +kernel
  have h : IsPrimitiveRootMod 3 4 := by
    rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf]
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [Finset.mem_singleton] at hq; subst hq; decide
  have hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g 4 := ⟨3, by norm_num, h⟩
  refine le_antisymm (leastPrimitiveRoot_le (by norm_num) h) (le_leastPrimitiveRoot hex ?_)
  intro a ha hlt hpa
  rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf] at hpa
  interval_cases a
  all_goals (revert hpa; decide)

/-- The least positive primitive root modulo $5$ is $2$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_5 : leastPrimitiveRoot 5 = 2 := by
  have ht : (5 : ℕ).totient = 4 := by decide
  have hpf : (4 : ℕ).primeFactors = {2} := by decide +kernel
  have h : IsPrimitiveRootMod 2 5 := by
    rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf]
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [Finset.mem_singleton] at hq; subst hq; decide
  have hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g 5 := ⟨2, by norm_num, h⟩
  refine le_antisymm (leastPrimitiveRoot_le (by norm_num) h) (le_leastPrimitiveRoot hex ?_)
  intro a ha hlt hpa
  rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf] at hpa
  interval_cases a
  all_goals (revert hpa; decide)

/-- The least positive primitive root modulo $7$ is $3$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_7 : leastPrimitiveRoot 7 = 3 := by
  have ht : (7 : ℕ).totient = 6 := by decide
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by decide +kernel
  have h : IsPrimitiveRootMod 3 7 := by
    rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf]
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  have hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g 7 := ⟨3, by norm_num, h⟩
  refine le_antisymm (leastPrimitiveRoot_le (by norm_num) h) (le_leastPrimitiveRoot hex ?_)
  intro a ha hlt hpa
  rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf] at hpa
  interval_cases a
  all_goals (revert hpa; decide)

/-- The least positive primitive root modulo $9$ is $2$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_9 : leastPrimitiveRoot 9 = 2 := by
  have ht : (9 : ℕ).totient = 6 := by decide
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by decide +kernel
  have h : IsPrimitiveRootMod 2 9 := by
    rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf]
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  have hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g 9 := ⟨2, by norm_num, h⟩
  refine le_antisymm (leastPrimitiveRoot_le (by norm_num) h) (le_leastPrimitiveRoot hex ?_)
  intro a ha hlt hpa
  rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf] at hpa
  interval_cases a
  all_goals (revert hpa; decide)

/-- The least positive primitive root modulo $25$ is $2$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_25 : leastPrimitiveRoot 25 = 2 := by
  have ht : (25 : ℕ).totient = 20 := by decide
  have hpf : (20 : ℕ).primeFactors = {2, 5} := by decide +kernel
  have h : IsPrimitiveRootMod 2 25 := by
    rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf]
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  have hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g 25 := ⟨2, by norm_num, h⟩
  refine le_antisymm (leastPrimitiveRoot_le (by norm_num) h) (le_leastPrimitiveRoot hex ?_)
  intro a ha hlt hpa
  rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf] at hpa
  interval_cases a
  all_goals (revert hpa; decide)

/-- The least positive primitive root modulo $49$ is $3$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_49 : leastPrimitiveRoot 49 = 3 := by
  have ht : (49 : ℕ).totient = 42 := by decide
  have hpf : (42 : ℕ).primeFactors = {2, 3, 7} := by decide +kernel
  have h : IsPrimitiveRootMod 3 49 := by
    rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf]
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have hex : ∃ g, 0 < g ∧ IsPrimitiveRootMod g 49 := ⟨3, by norm_num, h⟩
  refine le_antisymm (leastPrimitiveRoot_le (by norm_num) h) (le_leastPrimitiveRoot hex ?_)
  intro a ha hlt hpa
  rw [isPrimitiveRootMod_iff (by norm_num), ht, hpf] at hpa
  interval_cases a
  all_goals (revert hpa; decide)

/-- $2$ is non-generous: the least positive primitive root modulo $2$ is $1$, but modulo $4$ it is $3$. -/
@[category test, AMS 11]
theorem isNonGenerousPrime_two : IsNonGenerousPrime 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [leastPrimitiveRoot_2, show (2 : ℕ) ^ 2 = 4 by norm_num, leastPrimitiveRoot_4]
  norm_num

/-- $3$ is not non-generous: the least positive primitive root is $2$ both modulo $3$ and modulo $9$. -/
@[category test, AMS 11]
theorem not_isNonGenerousPrime_three : ¬ IsNonGenerousPrime 3 := by
  rintro ⟨-, h⟩
  rw [leastPrimitiveRoot_3, show (3 : ℕ) ^ 2 = 9 by norm_num, leastPrimitiveRoot_9] at h
  exact h rfl

/-- $5$ is not non-generous: the least positive primitive root is $2$ both modulo $5$ and modulo $25$. -/
@[category test, AMS 11]
theorem not_isNonGenerousPrime_five : ¬ IsNonGenerousPrime 5 := by
  rintro ⟨-, h⟩
  rw [leastPrimitiveRoot_5, show (5 : ℕ) ^ 2 = 25 by norm_num, leastPrimitiveRoot_25] at h
  exact h rfl

/-- $7$ is not non-generous: the least positive primitive root is $3$ both modulo $7$ and modulo $49$. -/
@[category test, AMS 11]
theorem not_isNonGenerousPrime_seven : ¬ IsNonGenerousPrime 7 := by
  rintro ⟨-, h⟩
  rw [leastPrimitiveRoot_7, show (7 : ℕ) ^ 2 = 49 by norm_num, leastPrimitiveRoot_49] at h
  exact h rfl

end NonGenerousPrime
