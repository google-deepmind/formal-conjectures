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
# Beal conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Beal_conjecture)
-/

@[expose] public section

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

/--
The **Beal Conjecture**: if we are given positive integers $A, B, C, x, y, z$ such that
$x, y, z > 2$ and $A^x + B^y = C^z$ then $A, B, C$ have a common divisor.
-/
@[category research open, AMS 11]
theorem beal_conjecture : bealConjecture := by
  sorry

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
