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

The conjecture holds: Høystad gave a Lean proof, registered as
[PALOMAR-2026-12-19-000149](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000149).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000149"]
theorem fermat_catalan : fermatCatalanConjecture := by
  sorry

/--
Assuming the $abc$ conjecture, only finitely many distinct triples $(a^m,b^n,c^k)$ satisfy
the Fermat–Catalan conditions. See Waldschmidt, §3.3, Conjecture 11
[PDF](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/abcLahoreProceedings.pdf).
-/
@[category research solved, AMS 11]
theorem fermat_catalan.variants.of_abc (habc : type_of% ABC.abc) : fermatCatalanConjecture := by
  refine (habc (1 / 84) (by norm_num)).subset ?_
  rintro _ ⟨f, ⟨hf, hcop, heq, hs⟩, rfl⟩
  have hA := pow_pos (hf 0) (f 3)
  have hB := pow_pos (hf 1) (f 4)
  refine ⟨hA, hB, pow_pos (hf 2) _, ?_, heq, ?_⟩
  · have hab := (show (f 0).Coprime (f 1) from hcop (by decide) (by decide) (by decide)).pow
      (f 3) (f 4)
    rw [← heq]
    simp [Set.pairwise_insert_of_symm, Nat.coprime_self_add_right, Nat.coprime_add_self_right]
    exact ⟨fun _ => hab.symm, fun _ => hab, fun _ => hab⟩
  let C := f 2 ^ f 5
  have hgt : (1 : ℝ) < C := by exact_mod_cast (show 1 < C by unfold C; omega)
  have hc : (0 : ℝ) < C := zero_lt_one.trans hgt
  have root (x p : ℕ) (hp : 0 < p) (hx : x ^ p ≤ C) : (x : ℝ) ≤ C ^ (1 / p : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hc.le (by positivity), Real.rpow_natCast]
    exact_mod_cast hx
  have hrad : ABC.radical (f 0 ^ f 3 * f 1 ^ f 4 * C) ≤ f 0 * f 1 * f 2 := by
    have h := Nat.radical_le_self_iff.mpr (mul_pos (mul_pos (hf 0) (hf 1)) (hf 2)).ne'
    rw [Nat.radical_eq_prod_primeFactors] at h
    have hn (i) := (hf i).ne'
    simpa [ABC.radical, C, Nat.primeFactors_mul, Nat.primeFactors_pow, mul_ne_zero_iff, hn] using h
  let s := (1 / f 3 : ℝ) + 1 / f 4 + 1 / f 5
  have hr : (ABC.radical (f 0 ^ f 3 * f 1 ^ f 4 * C) : ℝ) ≤ C ^ s := by
    refine (Nat.cast_le.mpr hrad).trans ?_
    simp only [s, Real.rpow_add hc, Nat.cast_mul]
    gcongr <;> exact root _ _ (hf _) (by unfold C; omega)
  refine (Real.rpow_le_rpow (by positivity) hr (by norm_num : (0 : ℝ) ≤ 1 + 1 / 84)).trans_lt ?_
  rw [← Real.rpow_mul hc.le]
  apply Real.rpow_lt_self_of_one_lt hgt
  simp [show Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} by decide, -one_div, ← add_assoc] at hs
  -- Scale by lcm(1, …, 7) to bound the reciprocal sum by 410/420.
  let P (x : ℝ) := 0 < x ∧ (x ≤ 60 ∨ x = 70 ∨ x = 84 ∨ x = 105 ∨ x = 140 ∨ x = 210 ∨ x = 420)
  have classify (p : ℕ) (hp : 0 < p) : P (420 * (1 / p)) := by
    refine ⟨by positivity, ?_⟩
    by_cases h7 : 7 ≤ p
    · left
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith [show (7 : ℝ) ≤ p by exact_mod_cast h7]
    interval_cases p <;> norm_num
  have gap (x y z : ℝ) (hx : P x) (hy : P y) (hz : P z) (h : x + y + z < 420) :
      x + y + z ≤ 410 := by
    unfold P at *
    grind (splits := 24)
  unfold s
  linarith [gap _ _ _ (classify _ (hf 3)) (classify _ (hf 4)) (classify _ (hf 5)) (by linarith)]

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
      Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c}.Finite := by
  sorry

end FermatCatalanConjecture
