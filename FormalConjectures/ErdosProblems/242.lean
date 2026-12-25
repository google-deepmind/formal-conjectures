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
# Erdős Problem 242

*References:*
- [erdosproblems.com/242](https://www.erdosproblems.com/242)
- [Si56] Sierpiński, W., Sur les décompositions de nombres rationnels en fractions primaires.
  Mathesis (1956), 16--32.
- [Mo69] Mordell, L. J., Diophantine equations. Pure and Applied Mathematics 30,
  Academic Press (1969), p. 288.
-/

@[expose] public section

open scoped Topology

namespace Erdos242

/--
For every $n>2$ there exist distinct integers $1 ≤ x < y < z$
such that $\frac 4 n = \frac 1 x + \frac 1 y + \frac 1 z$.
-/
@[category research open, AMS 11]
theorem erdos_242 (n : ℕ) (hn : 2 < n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  sorry

/--
Schinzel conjectured (see [Si56]) the generalisation that, for any fixed $a$, if $n$ is sufficiently
large in terms of $a$ then there exist distinct integers $1\leq x < y < z$ such that
$\frac{a}{n} = \frac{1}{x}+\frac{1}{y}+\frac{1}{z}.$
-/
@[category research open, AMS 11]
theorem erdos_242.variants.schinzel_generalization
    (a : ℕ) (ha : 0 < a) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  sorry

/--
Mordell [Mo69] showed that the Erdős–Straus conjecture holds for every $n > 2$ unless
$n \equiv 1, 121, 169, 289, 361$ or $529 \pmod{840}$.
-/
@[category research solved, AMS 11]
theorem erdos_242.variants.mordell (n : ℕ) (hn : 2 < n)
    (h : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- The Erdős–Straus conjecture for strictly increasing denominators reduces to odd primes.
A representation for a divisor scales to its multiples; the exceptional base case is
$\frac{4}{4}=\frac{1}{2}+\frac{1}{3}+\frac{1}{6}$. -/
@[category API, AMS 11]
theorem erdos_242.iff_odd_primes :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
    (∀ p : ℕ, p.Prime → 2 < p → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) := by
  constructor
  · exact fun h p _ hp => h p hp
  · intro h n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have scale (d m : ℕ) (hd : n = d * m) (hm : 0 < m)
          (hrep : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
            (4 / d : ℚ) = 1 / x + 1 / y + 1 / z) :
          ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
            (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
        obtain ⟨x, y, z, hx, hxy, hyz, hxyz⟩ := hrep
        refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm,
          Nat.mul_lt_mul_of_pos_right hxy hm, Nat.mul_lt_mul_of_pos_right hyz hm, ?_⟩
        rw [hd]
        simp only [Nat.cast_mul, div_mul_eq_div_div]
        simpa only [add_div] using congrArg (fun q : ℚ => q / (m : ℚ)) hxyz
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      change n = p * m at hm
      by_cases he : p = 2
      · rw [he] at hm
        by_cases hm₂ : m = 2
        · have hfour : n = 4 := by omega
          rw [hfour]
          exact ⟨2, 3, 6, by norm_num⟩
        · exact scale m 2 (by omega) (by decide) (ih m (by omega) (by omega))
      · have hm₀ : 0 < m := by
          by_contra! hzero
          simp [show m = 0 by omega] at hm
          omega
        exact scale p m hm hm₀ (h p hp (lt_of_le_of_ne hp.two_le (Ne.symm he)))

end Erdos242
