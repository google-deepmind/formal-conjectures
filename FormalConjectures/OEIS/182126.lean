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
# Product of two consecutive primes modulo the next prime

The sequence is defined by
$$a(n) = \mathrm{prime}(n) \cdot \mathrm{prime}(n+1) \bmod \mathrm{prime}(n+2),$$
where $\mathrm{prime}(k)$ is the $k$-th prime number ($\mathrm{prime}(1)=2$).

*References:*
- [A182126](https://oeis.org/A182126)-/

@[expose] public section

namespace OeisA182126

/-- $\mathrm{prime}(k)$ is the $k$-th prime number ($\mathrm{prime}(1) = 2$). -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- $a(n) = \mathrm{prime}(n) \cdot \mathrm{prime}(n+1) \bmod \mathrm{prime}(n+2)$. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (prime n * prime (n + 1)) % prime (n + 2)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := (2).nth_count (by decide : (2).Prime)
  have h1 : Nat.nth Nat.Prime 1 = 3 := (3).nth_count (by decide : (3).Prime)
  have h2 : Nat.nth Nat.Prime 2 = 5 := (5).nth_count (by decide : (5).Prime)
  show (Nat.nth Nat.Prime 0 * Nat.nth Nat.Prime 1) % Nat.nth Nat.Prime 2 = 1
  rw [h0, h1, h2]

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  have h1 : Nat.nth Nat.Prime 1 = 3 := (3).nth_count (by decide : (3).Prime)
  have h2 : Nat.nth Nat.Prime 2 = 5 := (5).nth_count (by decide : (5).Prime)
  have h3 : Nat.nth Nat.Prime 3 = 7 := (7).nth_count (by decide : (7).Prime)
  show (Nat.nth Nat.Prime 1 * Nat.nth Nat.Prime 2) % Nat.nth Nat.Prime 3 = 1
  rw [h1, h2, h3]

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by
  have h2 : Nat.nth Nat.Prime 2 = 5 := (5).nth_count (by decide : (5).Prime)
  have h3 : Nat.nth Nat.Prime 3 = 7 := (7).nth_count (by decide : (7).Prime)
  have h4 : Nat.nth Nat.Prime 4 = 11 := (11).nth_count (by decide : (11).Prime)
  show (Nat.nth Nat.Prime 2 * Nat.nth Nat.Prime 3) % Nat.nth Nat.Prime 4 = 2
  rw [h2, h3, h4]

@[category test, AMS 11]
theorem a_4 : a 4 = 12 := by
  have h3 : Nat.nth Nat.Prime 3 = 7 := (7).nth_count (by decide : (7).Prime)
  have h4 : Nat.nth Nat.Prime 4 = 11 := (11).nth_count (by decide : (11).Prime)
  have h5 : Nat.nth Nat.Prime 5 = 13 := (13).nth_count (by decide : (13).Prime)
  show (Nat.nth Nat.Prime 3 * Nat.nth Nat.Prime 4) % Nat.nth Nat.Prime 5 = 12
  rw [h3, h4, h5]

/-- Count of occurrences of value $v$ among $a(1), \dots, a(x)$. -/
noncomputable def countA (x v : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun n => 1 ≤ n ∧ a n = v).card

/-- $v_0$ is a most frequent value among $a(1), \dots, a(x)$. -/
def IsMostFrequent (x v₀ : ℕ) : Prop :=
  ∀ v : ℕ, countA x v ≤ countA x v₀

/-- Robert Israel's criterion for the gap identity in A182126. -/
@[category API, AMS 11]
theorem a_eq_gap_product_iff (n : ℕ) (hn : 0 < n) :
    let b := prime (n + 2) - prime n
    let c := prime (n + 2) - prime (n + 1)
    a n = b * c ↔ b * c < prime (n + 2) := by
  intro b c
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h₁ : prime n < prime (n + 2) := mono (by omega : n - 1 < n + 2 - 1)
  have h₂ : prime (n + 1) < prime (n + 2) := mono (by omega : n + 1 - 1 < n + 2 - 1)
  have h : prime n * prime (n + 1) ≡ b * c [MOD prime (n + 2)] := by
    rw [Nat.modEq_iff_dvd]
    dsimp only [b, c]
    push_cast [Nat.cast_sub h₁.le, Nat.cast_sub h₂.le]
    exact ⟨(prime (n + 2) : ℤ) - prime n - prime (n + 1), by ring⟩
  unfold Nat.ModEq at h
  rw [a, ite_eq_right hn.ne', h]
  refine ⟨fun he => ?_, Nat.mod_eq_of_lt⟩
  exact he.symm.trans_lt (Nat.mod_lt _ (by omega : 0 < prime (n + 2)))

/-- Check the prime values through the last exceptional index of the gap identity. -/
@[category test, AMS 11]
theorem prime_values_le_61 (n : ℕ) (hn : 0 < n) (hle : n ≤ 61) :
    (a n).Prime → a n ∈ ([2, 7, 11, 13, 29] : List ℕ) := by
  let p : Fin 63 → ℕ :=
    ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
      79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
      167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
      257, 263, 269, 271, 277, 281, 283, 293, 307]
  have hp : ∀ i : Fin 63, (p i).Prime ∧ Nat.count Nat.Prime (p i) = i.val := by
    decide +kernel
  have h (i : Fin 63) : Nat.nth Nat.Prime i.val = p i :=
    (congrArg (Nat.nth Nat.Prime) (hp i).2.symm).trans (Nat.nth_count (hp i).1)
  have ht : ∀ i : Fin 61,
      let r := p i.castSucc.castSucc * p i.succ.castSucc % p i.succ.succ
      r.Prime → r ∈ ([2, 7, 11, 13, 29] : List ℕ) := by decide +kernel
  obtain ⟨i, rfl⟩ : ∃ i : Fin 61, n = i.val + 1 := ⟨⟨n - 1, by omega⟩, by dsimp; omega⟩
  rw [a, ite_eq_right hn.ne']
  have he (j : ℕ) (hj : j < 63) : prime (j + 1) = p ⟨j, hj⟩ := h ⟨j, hj⟩
  rw [he i.val (by omega), he (i.val + 1) (by omega), he (i.val + 2) (by omega)]
  exact ht i

/-- Sunsu Jeong's conditional answer to Hugo Pfoertner's question in A182126.
The gap identity is an explicit hypothesis. -/
@[category test, AMS 11]
theorem prime_values_of_gap_identity
    (h : ∀ m : ℕ, 61 < m → a m = (prime (m + 2) - prime m) *
      (prime (m + 2) - prime (m + 1))) (n : ℕ) (hn : 0 < n) :
    (a n).Prime ↔ a n ∈ ([2, 7, 11, 13, 29] : List ℕ) := by
  constructor
  case mpr =>
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h' | h' | h' | h' | h') <;> rw [h'] <;> decide
  by_cases hle : n ≤ 61
  · exact prime_values_le_61 n hn hle
  intro hp
  rw [h n (by omega)] at hp
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h₁ : prime n < prime (n + 1) := mono (by omega : n - 1 < n + 1 - 1)
  have h₂ : prime (n + 1) < prime (n + 2) := mono (by omega : n + 1 - 1 < n + 2 - 1)
  have hp' (i : ℕ) : (prime i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have := (hp' n).two_le
  have ho := (hp' (n + 1)).eq_two_or_odd
  have ho' := (hp' (n + 2)).eq_two_or_odd
  exact (Nat.not_prime_mul (by omega) (by omega) hp).elim

/--
Conjecture: For $x > 10^9$, the most frequent value in $a(n)$, $n=1\dots x$, has form $120k$.
-/
@[category research open, AMS 11]
theorem conjecture1 (x : ℕ) (hx : 10 ^ 9 < x) (v₀ : ℕ) (hv : IsMostFrequent x v₀) :
    120 ∣ v₀ := by
  sorry

/--
Let $b = \mathrm{prime}(n+2) - \mathrm{prime}(n)$ and $c = \mathrm{prime}(n+2) - \mathrm{prime}(n+1)$.
Conjecture: for $n > 61$, $a(n) = b \cdot c$.
- _Charles R Greathouse IV_, May 11 2012
-/
@[category research open, AMS 11]
theorem conjecture2 (n : ℕ) (hn : 61 < n) :
    let b := prime (n + 2) - prime n
    let c := prime (n + 2) - prime (n + 1)
    a n = b * c := by
  sorry

/--
Are 2, 7, 11, 13, 29 the only primes in this sequence?
- _Hugo Pfoertner_, Sep 22 2025
-/
@[category research open, question, AMS 11]
theorem conjecture3 :
    ∀ n : ℕ, 0 < n → ((a n).Prime ↔ a n ∈ ([2, 7, 11, 13, 29] : List ℕ)) := by
  sorry

end OeisA182126
