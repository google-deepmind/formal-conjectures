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
For every $n > 2$ with $n \equiv 1 \pmod{12}$, if $(n + 3) / 4$ has a divisor $q \equiv 2 \pmod 3$,
then there exist distinct integers $1 \le x < y < z$ such that
$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$.
-/
@[category research solved, AMS 11]
theorem erdos_242.variants.mod_twelve_divisor
    (n : ℕ) (hn : 2 < n) (hn12 : n % 12 = 1)
    (hdiv : ∃ q, q ∣ (n + 3) / 4 ∧ q % 3 = 2) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨q, ⟨v, hv⟩, hq3⟩ := hdiv
  set x := (n + 3) / 4
  have hx4 : 4 * x = n + 3 := by omega
  have hx1 : 1 ≤ x := by omega
  have hq2 : 2 ≤ q := by omega
  have hv1 : 1 ≤ v := by
    by_contra hv0
    have : v = 0 := by omega
    simp [this] at hv
    omega
  have hu3 : 3 ∣ n * q + 1 := by
    have : (n * q + 1) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, show n % 3 = 1 by omega, hq3]
    exact Nat.dvd_of_mod_eq_zero this
  obtain ⟨u, hu⟩ := hu3
  have hqu : q < u := by nlinarith
  refine ⟨x, u * v, n * x * u, hx1, ?_, ?_, ?_⟩
  · calc x = q * v := hv
      _ < u * v := Nat.mul_lt_mul_of_pos_right hqu (by omega)
  · have hnx : 1 < n * q := by nlinarith
    calc u * v = 1 * (u * v) := (one_mul _).symm
      _ < (n * q) * (u * v) := Nat.mul_lt_mul_of_pos_right hnx (by nlinarith)
      _ = n * (q * v) * u := by ring
      _ = n * x * u := by rw [← hv]
  · have hx4q : (4 : ℚ) * x = n + 3 := by exact_mod_cast hx4
    have hvq : (x : ℚ) = q * v := by exact_mod_cast hv
    have huq : (n : ℚ) * q + 1 = 3 * u := by exact_mod_cast hu
    have hu1 : 1 ≤ u := by omega
    push_cast
    field_simp
    linear_combination (u : ℚ) * v * hx4q - (v : ℚ) * huq - (n : ℚ) * hvq

end Erdos242
