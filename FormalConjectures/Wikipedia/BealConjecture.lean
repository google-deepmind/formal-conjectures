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
# Beal conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Beal_conjecture)
- [OAI26] OpenAI, *Beal's conjecture and primes of order three*, OpenAI Math Release preprint
  (14 December 2026, not yet refereed),
  [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf),
  [Lean development](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/GCD.lean).
-/

@[expose] public section

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

/--
The **Beal Conjecture**: if we are given positive integers $A, B, C, x, y, z$ such that
$x, y, z > 2$ and $A^x + B^y = C^z$ then $A, B, C$ have a common divisor.

The linked Lean proof is a port of OpenAI's Lean development [OAI26].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000279"]
theorem beal_conjecture : bealConjecture := by
  sorry

/--
Assuming the *abc* conjecture, only finitely many distinct triples $(A^x,B^y,C^z)$ satisfy
$A^x+B^y=C^z$ with $A,B,C$ positive, $A,B$ coprime and $x,y,z>2$.

See [Waldschmidt, §3.3](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/abcLahoreProceedings.pdf)
for the more general Fermat–Catalan bound under *abc*.
-/
@[category research solved, AMS 11]
theorem beal_conjecture.variants.finite_of_abc
    (habc : type_of% ABC.abc) :
    {t : ℕ × ℕ × ℕ | ∃ A B C x y z : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧
      2 < x ∧ 2 < y ∧ 2 < z ∧ A ^ x + B ^ y = C ^ z ∧ t = (A ^ x, B ^ y, C ^ z)}.Finite := by
  refine (habc (1 / 12) (by norm_num)).subset ?_
  rintro _ ⟨A, B, C, x, y, z, hA, hB, hC, hAB, hx, hy, hz, heq, rfl⟩
  have hp : ({A ^ x, B ^ y, C ^ z} : Set ℕ).Pairwise Nat.Coprime := by
    rw [← heq]
    simp [Set.pairwise_insert_of_symm, Nat.coprime_self_add_right, Nat.coprime_add_self_right]
    exact ⟨fun _ => (hAB.pow x y).symm, fun _ => hAB.pow x y, fun _ => hAB.pow x y⟩
  refine ⟨by positivity, by positivity, by positivity, hp, heq, ?_⟩
  have hrad : ABC.radical (A ^ x * B ^ y * C ^ z) ≤ A * B * C := by
    have h := Nat.radical_le_self_iff.mpr (show A * B * C ≠ 0 by positivity)
    rw [Nat.radical_eq_prod_primeFactors] at h
    unfold ABC.radical
    simpa (disch := positivity) only [Nat.primeFactors_mul, Nat.primeFactors_pow, id_eq] using h
  have hne : ¬ (x = 3 ∧ y = 3 ∧ z = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremThree A B C hA.ne' hB.ne' hC.ne' heq
  -- Each base raised to the twelfth power is at most (C^z)^4, and one is at most (C^z)^3.
  let e (n : ℕ) := if n = 3 then 4 else 3
  have bound (a n : ℕ) (ha : 0 < a) (hn : 2 < n) (h : a ^ n ≤ C ^ z) :
      a ^ 12 ≤ (C ^ z) ^ e n := by
    refine le_trans ?_ (Nat.pow_le_pow_left h (e n))
    rw [← pow_mul]
    apply Nat.pow_le_pow_right ha
    unfold e
    split <;> omega
  have hr : ABC.radical (A ^ x * B ^ y * C ^ z) ^ 12 ≤ (C ^ z) ^ 11 := by
    refine (Nat.pow_le_pow_left hrad 12).trans ?_
    rw [mul_pow, mul_pow]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (bound A x hA hx (by omega))
      (bound B y hB hy (by omega))) (bound C z hC hz le_rfl)).trans ?_
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by positivity)
    unfold e
    split_ifs <;> omega
  have hpos : (0 : ℝ) < (C ^ z : ℕ) := by positivity
  have hr' : (ABC.radical (A ^ x * B ^ y * C ^ z) : ℝ) ≤ (C ^ z : ℕ) ^ (11 / 12 : ℝ) := by
    rw [div_eq_mul_inv, Real.rpow_mul hpos.le,
      Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    exact_mod_cast hr
  have hgt : 1 < C ^ z := by
    have := pow_pos hA x
    have := pow_pos hB y
    omega
  refine (Real.rpow_le_rpow (by positivity) hr' (by norm_num : (0 : ℝ) ≤ 1 + 1 / 12)).trans_lt ?_
  rw [← Real.rpow_mul hpos.le]
  exact Real.rpow_lt_self_of_one_lt (by exact_mod_cast hgt) (by norm_num)

/--
A solved variant of the Beal conjecture for the exponents (11, 11, 5): the residual case.
Let $a, b, c$ be integers with $abc \ne 0$, $\gcd(a, b, c) = 1$ and $a^{11} + b^{11} = c^5$.
If $10 \mid ab$, then $11 \mid a + b$.

Chen–Koutsianas [arXiv:2210.02316, Thm 1.1] and Billerey–Chen–Dieulefait–Freitas
[arXiv:2205.15861, Thm 1.5] reduce $x^{11} + y^{11} = z^5$ to this case. The formal proof adapts
the method of Best–Dahmen–Freitas [arXiv:2510.12092] for $x^{13} + y^{13} = z^5$. The same route
was sketched earlier in M. Jaswal, *The generalized Fermat equation $x^{11} + y^{11} = z^5$*
(unrefereed preprint, 2026), Remark 7.12; that preprint claims the full equation by another route.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000059"]
theorem beal_conjecture.variants.eleven_eleven_five_residual (a b c : ℤ)
    (h : a * b * c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a ^ 11 + b ^ 11 = c ^ 5)
    (h10 : (10 : ℤ) ∣ a * b) : (11 : ℤ) ∣ a + b := by
  sorry

/--
A solved variant of the Beal conjecture for the exponents (17, 17, 5): if $A, B, C$ are positive
integers with $A^{17} + B^{17} = C^5$, then $A, B, C$ have a common divisor greater than $1$.

The formal proof also excludes every primitive integer solution of $a^{17} + b^{17} = c^5$ with
$abc \ne 0$. The unrefereed preprints of Mihăilescu [arXiv:2509.18275] and Zhou [arXiv:2510.05448]
claim broader results covering this case.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000016"]
theorem beal_conjecture.variants.seventeen_seventeen_five {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 5 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/--
Solved variants of the Beal conjecture for 21 exponent triples $(p, p, q)$: for each listed pair of
primes $(p, q)$, if $A, B, C$ are positive integers with $A^p + B^p = C^q$, then $A, B, C$ have a
common divisor greater than $1$.

The formal proof also excludes every primitive integer solution of $a^p + b^p = c^q$ with
$abc \ne 0$ for these pairs. Partial or conditional results were known for some of them:
Billerey–Chen–Dieulefait–Freitas [arXiv:2205.15861, arXiv:2308.07062] and Dahmen–Siksek
[arXiv:1309.4030] for $(7, 7, q)$ and $(11, 11, q)$, Chen–Koutsianas [arXiv:2210.02316, Thm 1.1]
for $(p, p, 5)$, and Best–Dahmen–Freitas [arXiv:2510.12092, preprint] for $(13, 13, q)$. No earlier
result was found for $(17, 17, 7)$, $(17, 17, 11)$, $(17, 17, 13)$, $(23, 23, 7)$, $(23, 23, 11)$,
$(29, 29, 7)$, $(41, 41, 7)$, $(47, 47, 13)$ and $(197, 197, 7)$. The unrefereed preprints of
Mihăilescu [arXiv:2509.18275] and Zhou [arXiv:2510.05448v1] claim broader results covering them.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000140"]
theorem beal_conjecture.variants.twenty_one_signatures {A B C p q : ℕ}
    (hpq : (p, q) ∈ ([(7, 11), (7, 23), (7, 29), (7, 43), (7, 71), (7, 197), (11, 5), (11, 7),
      (11, 13), (13, 7), (13, 11), (17, 7), (17, 11), (17, 13), (23, 7), (23, 11), (29, 7), (41, 7),
      (47, 13), (151, 5), (197, 7)] : List (ℕ × ℕ))) :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ p + B ^ p = C ^ q → 1 < Finset.gcd {A, B, C} id := by
  sorry

/--
The Beal Conjecture implies Fermat's last theorem
-/
@[category textbook, AMS 11]
theorem flt_of_beal_conjecture (H : bealConjecture) :
    FermatLastTheorem := by
  intro n hn x y z hx hy hz
  by_contra h
  apply mul_ne_zero (mul_ne_zero hx hy) hz
  by_contra H''
  obtain ⟨hx, hy, hz⟩ : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by aesop
  set G := Finset.gcd {x, y, z} id
  set x' := (x / G : ℕ)
  set y' := (y / G : ℕ)
  set z' := (z / G : ℕ)
  obtain ⟨hGx, hGy, hGz⟩ : G ∣ x ∧ G ∣ y ∧ G ∣ z := by
    refine ⟨?_, ?_, ?_⟩ <;> apply Finset.gcd_dvd (by aesop)
  obtain ⟨hx', hy', hz'⟩ : x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      apply Nat.div_ne_zero_iff_of_dvd (by assumption) |>.mpr ⟨(by assumption), _⟩ <;> aesop
  have Hxyz' : x'^n + y'^n = z'^n := by
    rwa [Nat.div_pow hGx, Nat.div_pow hGy, Nat.div_pow hGz,
      ←Nat.add_div_of_dvd_right, Nat.div_left_inj (dvd_add _ _)]
    all_goals apply pow_dvd_pow_of_dvd ; assumption
  apply ne_of_lt <| H hx' hy' hz' hn hn hn Hxyz'
  rw [←Finset.gcd_div_id_eq_one (Finset.mem_insert_self x {y, z}) (by trivial),
    Finset.gcd_eq_gcd_image, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton]

end BealConjecture
