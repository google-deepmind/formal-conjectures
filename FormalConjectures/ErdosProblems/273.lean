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
# Erdős Problem 273

*References:*
- [erdosproblems.com/273](https://www.erdosproblems.com/273)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
-/

@[expose] public section

namespace Erdos273

/--
Is there a covering system all of whose moduli are of the form $p-1$ for some primes $p \geq 5$?
-/
@[category research open, question, AMS 5 11]
theorem erdos_273 : ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} := by
  sorry

/--
Is there a covering system all of whose moduli are of the form $p-1$ for some primes $p \geq 3$?

Selfridge gave such a covering system with moduli among the divisors of $360$ [ErGr80, p. 24].
-/
@[category research solved, question, AMS 5 11]
theorem erdos_273.variants.three : ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} := by
  have hcov : ∀ k : Fin 360, ∃ i : Fin 12,
      (k : ℕ) % ![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180] i =
        ![0, 1, 1, 1, 3, 5, 5, 11, 3, 47, 71, 179] i := by
    decide +kernel
  have hM : ∀ i : Fin 12, ![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180] i ∣ 360 ∧
      2 ≤ ![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180] i ∧
      (![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180] i + 1).Prime := by
    decide +kernel
  have hinj : Function.Injective ![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180] := by decide
  set M : Fin 12 → ℕ := ![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180]
  set R : Fin 12 → ℕ := ![0, 1, 1, 1, 3, 5, 5, 11, 3, 47, 71, 179]
  refine ⟨{
    ι := Fin 12
    residue := R
    moduli := fun i => Ideal.span {M i}
    unionCovers := Set.eq_univ_of_forall fun n => ?_
    ne_bot := fun i => ?_
    ne_top := fun i => ?_
    injective_moduli := fun i j h => ?_ }, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hcov ⟨n % 360, Nat.mod_lt n (by norm_num)⟩
    rw [Fin.val_mk, Nat.mod_mod_of_dvd n (hM i).1] at hi
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_add.mpr ⟨R i, rfl, M i * (n / M i),
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), by rw [← hi, Nat.mod_add_div]⟩⟩
  · have := (hM i).2.1
    rw [Ne, Ideal.span_singleton_eq_bot]
    omega
  · have := (hM i).2.1
    rw [Ne, Ideal.span_singleton_eq_top, Nat.isUnit_iff]
    omega
  · exact hinj (associated_iff_eq.mp (Ideal.span_singleton_eq_span_singleton.mp h))
  · exact ⟨M i + 1, (hM i).2.2, by have := (hM i).2.1; omega, by simp⟩

end Erdos273
