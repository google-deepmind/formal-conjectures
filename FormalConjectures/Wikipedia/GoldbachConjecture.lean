/-
Copyright 2025 The Formal Conjectures Authors.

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
# Goldbach's conjecture and variants

*References:*
- [Landau Problems Wikipedia Page](https://en.wikipedia.org/wiki/Landau%27s_problems#Twin_prime_conjecture)
- [Goldbach's Conjecture Wikipedia Page](https://en.wikipedia.org/wiki/Goldbach%27s_conjecture)
- J. R. Chen, *On the representation of a larger even integer as the sum of a prime and the
  product of at most two primes*, Sci. Sinica **16** (1973), 157–176.
- H. L. Montgomery and R. C. Vaughan, *The exceptional set in Goldbach's problem*, Acta Arith.
  **27** (1975), 353–370.
- H. Levy, *On Goldbach's conjecture*, Math. Gaz. **47** (1963), 274.
-/

@[expose] public section

namespace GoldbachConjecture

/-- `IsGoldbachSum n` holds when `n` is the sum of two prime numbers. -/
def IsGoldbachSum (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

/-- `IsChenAlmostPrime m` ($P_2$) holds when `m` is either prime or the product of two primes
(counted with multiplicity). -/
def IsChenAlmostPrime (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ m = q₁ * q₂

/--
Can every even integer greater than 2 be written as the sum of two primes?
-/
@[category research open, question, AMS 11]
theorem goldbach :
    ∀ n : ℕ, 2 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q := by
  sorry

/-- Equivalence between `goldbach` (stated with `Prime`) and `IsGoldbachSum` (stated with
`Nat.Prime`). -/
@[category API, AMS 11]
theorem goldbach_iff_forall_even_isGoldbachSum :
    type_of% @goldbach ↔ ∀ n : ℕ, 2 < n → Even n → IsGoldbachSum n := by
  simp [IsGoldbachSum, Nat.prime_iff]

/-- Complementary small-prime divisor duality: if `n` is not a sum of two primes, then for every
prime `p` with `p + 2 ≤ n`, the shifted partner `n - p` has a prime divisor `q₁` satisfying
`q₁ ∣ (n - p)` and `q₁ ^ 2 ≤ n - p`. -/
@[category API, AMS 11]
theorem not_isGoldbachSum_exists_small_prime_dvd {n : ℕ} (h : ¬ IsGoldbachSum n)
    {p : ℕ} (hp : Nat.Prime p) (hp_lt : p + 2 ≤ n) :
    ∃ q₁ : ℕ, Nat.Prime q₁ ∧ q₁ ∣ (n - p) ∧ q₁ ^ 2 ≤ n - p := by
  have hm : ¬ Nat.Prime (n - p) := fun hq => h ⟨p, n - p, hp, hq, by omega⟩
  exact ⟨(n - p).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd (n - p),
    Nat.minFac_sq_le_self (by omega) hm⟩

/-- **Chen's theorem (1973):** Every sufficiently large even integer can be written as the sum of a
prime and an almost-prime $P_2$ (`IsChenAlmostPrime`). -/
@[category research solved, AMS 11]
theorem chen_theorem :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n →
      ∃ p m : ℕ, Nat.Prime p ∧ IsChenAlmostPrime m ∧ n = p + m := by
  sorry

/-- Quadratic-character parity separation on `IsChenAlmostPrime`: for any multiplicative map
`χ : ℕ → ℤ` taking values in `{-1, 1}` on primes dividing `m`, if `m` satisfies
`IsChenAlmostPrime m` and `χ m = -1`, then either `m` is prime with `1 - χ m = 2`, or `m = q₁ * q₂`
is a semiprime whose factorized local inert weight `(1 - χ q₁) * (1 - χ q₂)` vanishes. -/
@[category API, AMS 11]
theorem isChenAlmostPrime_quadratic_inert_split {m : ℕ} (hm : IsChenAlmostPrime m)
    (χ : ℕ → ℤ) (hmul : ∀ a b : ℕ, χ (a * b) = χ a * χ b)
    (hpm : ∀ p : ℕ, Nat.Prime p → p ∣ m → χ p = 1 ∨ χ p = -1)
    (hinert : χ m = -1) :
    (Nat.Prime m ∧ 1 - χ m = 2) ∨
      ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ m = q₁ * q₂ ∧
        (χ q₁ = 1 ∨ χ q₂ = 1) ∧ (1 - χ q₁) * (1 - χ q₂) = 0 := by
  rcases hm with hp | ⟨q₁, q₂, hq₁, hq₂, rfl⟩
  · exact Or.inl ⟨hp, by omega⟩
  · refine Or.inr ⟨q₁, q₂, hq₁, hq₂, rfl, ?_⟩
    have h1 := hpm q₁ hq₁ (dvd_mul_right q₁ q₂)
    have h2 := hpm q₂ hq₂ (dvd_mul_left q₂ q₁)
    rw [hmul] at hinert
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso; rw [h1, h2] at hinert; norm_num at hinert
    · exact ⟨Or.inl h1, by rw [h1]; ring⟩
    · exact ⟨Or.inr h2, by rw [h2]; ring⟩
    · exfalso; rw [h1, h2] at hinert; norm_num at hinert

open scoped Classical in
/-- **Montgomery–Vaughan exceptional-set bound (1975):** There exist constants $\delta > 0$ and
$C > 0$ such that for all $X \ge 1$, the number of even integers $2 < n \le X$ that are not sums of
two primes is at most $C X^{1 - \delta}$. -/
@[category research solved, AMS 11]
theorem montgomery_vaughan_exceptional_set :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 3 X).filter (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  sorry

/-- **Levy's conjecture (1963):** Every odd integer greater than $5$ can be written as $p + 2q$,
where $p$ and $q$ are primes. -/
@[category research open, AMS 11]
theorem levy_conjecture :
    ∀ n : ℕ, 5 < n → Odd n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  sorry

end GoldbachConjecture

namespace TernaryGoldbachConjecture

/--
Can every odd integer greater than 5 be written as the sum of three primes?
(A prime may be used more than once.)

NB. While Harald Helfgott's solution is not published in a peer-reviewed journal yet,
his results seem generally accepted.
-/
@[category research solved, AMS 11]
theorem ternaryGoldbach (n : ℕ) (hn : 5 < n) (hn_odd : Odd n) :
    ∃ p q r, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r := by
  sorry

end TernaryGoldbachConjecture
