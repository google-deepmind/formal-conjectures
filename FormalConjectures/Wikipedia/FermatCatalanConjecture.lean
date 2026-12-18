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
public import FormalConjectures.Wikipedia.ABC

/-!
# Fermat-Catalan conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Fermat-Catalan_conjecture)
-/

@[expose] public section

open scoped Function

namespace FermatCatalanConjecture

/--
The set of solutions to the Fermat-Catalan Conjecture, i.e. the
set of solutions $(a,b,c,m,n,k)$ to the equation $a^m + b^n = c^k$
where $\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite


/--
The **Fermat–Catalan conjecture** states that the equation
$a^m + b^n = c^k$ has only finitely many solutions $(a,b,c,m,n,k)$ with distinct triplets of values
$(a^m, b^n, c^k)$ where $a, b, c$ are positive coprime integers and $m, n, k$ are positive integers satisfying
$\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
@[category research open, AMS 11]
theorem fermat_catalan : fermatCatalanConjecture := by
  sorry

@[category API, AMS 11]
private lemma reciprocal_sum_le {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    (1 / m : ℝ) + 1 / n + 1 / k ≤ 41 / 42 := by
  -- Scaling by lcm(1, …, 7) makes the first seven reciprocals integral.
  let P (x : ℝ) := 0 < x ∧ (x ≤ 60 ∨ x = 70 ∨ x = 84 ∨ x = 105 ∨ x = 140 ∨ x = 210 ∨ x = 420)
  have classify (p : ℕ) (hp : 0 < p) : P (420 * (1 / p)) := by
    refine ⟨by positivity, ?_⟩
    by_cases h7 : 7 ≤ p
    · left
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith [show (7 : ℝ) ≤ p by exact_mod_cast h7]
    interval_cases p <;> norm_num
  have gap (x y z : ℝ) (hx : P x) (hy : P y) (hz : P z) (hs : x + y + z < 420) :
      x + y + z ≤ 410 := by
    unfold P at *
    grind (splits := 24)
  linarith [gap _ _ _ (classify m hm) (classify n hn) (classify k hk) (by linarith)]

@[category API, AMS 11]
private lemma radical_le_rpow {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (heq : a ^ m + b ^ n = c ^ k)
    (hs : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    (ABC.radical (a ^ m * b ^ n * c ^ k) : ℝ) ≤ (c ^ k : ℕ) ^ (41 / 42 : ℝ) := by
  have hrad : ABC.radical (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
    have h := Nat.radical_le_self_iff.mpr (show a * b * c ≠ 0 by positivity)
    rw [Nat.radical_eq_prod_primeFactors] at h
    unfold ABC.radical
    simpa (disch := positivity) only [Nat.primeFactors_mul, Nat.primeFactors_pow, id_eq] using h
  have hC : (0 : ℝ) < (c ^ k : ℕ) := by positivity
  have root (x p : ℕ) (hp : 0 < p) (hx : x ^ p ≤ c ^ k) :
      (x : ℝ) ≤ (c ^ k : ℕ) ^ (1 / p : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hC.le (by positivity),
      Real.rpow_natCast]
    exact_mod_cast hx
  calc
    _ ≤ ((a * b * c : ℕ) : ℝ) := by exact_mod_cast hrad
    _ ≤ (c ^ k : ℕ) ^ ((1 / m : ℝ) + 1 / n + 1 / k) := by
      rw [Real.rpow_add hC, Real.rpow_add hC, Nat.cast_mul, Nat.cast_mul]
      gcongr
      · exact root a m hm (by omega)
      · exact root b n hn (by omega)
      · exact root c k hk le_rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pow_pos hc k)
      (reciprocal_sum_le hm hn hk hs)

/--
Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), only finitely many distinct
triples $(a^m,b^n,c^k)$ satisfy the Fermat–Catalan conditions.

See Waldschmidt, §3.3, Conjecture 11
[PDF](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/abcLahoreProceedings.pdf).
-/
@[category research solved, AMS 11]
theorem fermat_catalan.variants.of_abc_lt_constant_mul
    (habc : type_of% ABC.abc.variants.lt_constant_mul) : fermatCatalanConjecture := by
  obtain ⟨K, hK⟩ := habc (1 / 84) (by norm_num)
  let d : ℝ := 1 - 41 / 42 * (1 + 1 / 84)
  let M := ⌊|K| ^ d⁻¹⌋₊
  refine (Set.finite_Iic (M, M, M)).subset ?_
  rintro _ ⟨f, ⟨hf, hcop, heq, hs⟩, rfl⟩
  let A := f 0 ^ f 3
  let B := f 1 ^ f 4
  let C := f 2 ^ f 5
  change A + B = C at heq
  have hA : 0 < A := pow_pos (hf 0) _
  have hB : 0 < B := pow_pos (hf 1) _
  have hC : 0 < C := pow_pos (hf 2) _
  have hAB : A.Coprime B :=
    (show (f 0).Coprime (f 1) from hcop (by decide) (by decide) (by decide)).pow _ _
  have hp : ({A, B, C} : Set ℕ).Pairwise Nat.Coprime := by
    rw [← heq]
    simp [Set.pairwise_insert_of_symm, Nat.coprime_self_add_right, Nat.coprime_add_self_right]
    exact ⟨fun _ => hAB.symm, fun _ => hAB, fun _ => hAB⟩
  simp [show Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} by decide, -one_div, ← add_assoc] at hs
  have hr := radical_le_rpow (hf 0) (hf 1) (hf 2) (hf 3) (hf 4) (hf 5) heq hs
  have bound : C ≤ M := by
    have hpos : (0 : ℝ) < C := by positivity
    apply Nat.le_floor
    rw [Real.le_rpow_inv_iff_of_pos hpos.le (abs_nonneg K) (by unfold d; norm_num)]
    unfold d
    rw [Real.rpow_sub hpos, Real.rpow_one, Real.rpow_mul hpos.le,
      div_le_iff₀ (by positivity)]
    refine (hK A B C hA hB hC hp heq).le.trans ?_
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) hr (by norm_num))
      (by positivity) (abs_nonneg _)
  change A ≤ M ∧ B ≤ M ∧ C ≤ M
  omega

/--
By the **Darmon-Granville** theorem,
for any fixed choice of positive integers m, n and k satisfying $\frac 1 m + \frac 1 n + \frac 1 k < 1$,
only finitely many coprime triples $(a, b, c)$ solving $a^m + b^n = c^k$ exist.
-/
@[category research solved, AMS 11]
theorem fermat_catalan.variants.darmon_granville
    (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (H : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a^m + b^n = c^k ∧
      ({a, b, c} : Set _).Pairwise Nat.Coprime}.Finite := by
  sorry

end FermatCatalanConjecture
