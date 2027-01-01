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
# Terai's conjecture on primitive Pythagorean triples

For a primitive Pythagorean triple $(a, b, c)$ of positive integers with $a^2 + b^2 = c^2$,
$a$ even, and $\gcd(a, b) = 1$, Terai [Te93, Te14] conjectured in 1993 that the
polynomial-exponential Diophantine equation $x^2 + b^y = c^z$ has the unique positive integer
solution $(x, y, z) = (a, 2, 2)$ (an analogue of Jeśmanowicz's conjecture $a^x + b^y = c^z$,
distinct from Terai's conjecture on purely exponential equations $a^x + b^y = c^z$ with
$x, y, z > 1$).

*References:*
- [Te93] N. Terai, [The Diophantine equation $x^2 + q^m = p^n$](https://doi.org/10.4064/aa-63-4-351-358),
  *Acta Arith.* **63** (1993), 351–358.
- [CD98] Z. Cao and X. Dong, [On Terai's conjecture](https://doi.org/10.3792/pjaa.74.127),
  *Proc. Japan Acad. Ser. A Math. Sci.* **74** (1998), 127–129.
- [BHV01] Yu. Bilu, G. Hanrot, and P. M. Voutier,
  [Existence of primitive divisors of Lucas and Lehmer numbers](https://doi.org/10.1515/crll.2001.080),
  *J. Reine Angew. Math.* **539** (2001), 75–122.
- [Te14] N. Terai, [A note on the Diophantine equation $x^2 + q^m = c^n$](https://doi.org/10.1017/S0004972713000981),
  *Bull. Aust. Math. Soc.* **90** (2014), 20–27.
- [Xi26] W. Xie, [Terai's Conjecture for Primitive Pythagorean Triples with
  $c \equiv 5 \pmod{8}$: Radical Obstruction, Arbitrary Prime-Factor Families, and Lean 4
  Formalization](https://doi.org/10.5281/zenodo.25637528) (`v1.0.1`, 2026).
-/

@[expose] public section

namespace TeraiPythagorean

/-- A triple $(a, b, c)$ of positive natural numbers is a primitive Pythagorean triple (normalized
with $a$ even) if $a^2 + b^2 = c^2$, $a$ is even, and $\gcd(a, b) = 1$. Requiring $a, b, c > 0$
excludes the degenerate triple $(0, 1, 1)$. -/
def IsPrimitivePythagorean (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ Even a ∧ a.Coprime b

/-- The classical triple $(4, 3, 5)$ is a primitive Pythagorean triple with
$5 \equiv 5 \pmod{8}$. -/
@[category test, AMS 11]
theorem isPrimitivePythagorean_4_3_5 : IsPrimitivePythagorean 4 3 5 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, rfl⟩, by norm_num⟩

/-- The adjacent-leg triple $(220, 21, 221)$ ($21 = 3 \cdot 7$,
$221 = 13 \cdot 17 \equiv 5 \pmod{8}$) is a primitive Pythagorean triple in which neither $b$ nor
$c$ is a prime power. -/
@[category test, AMS 11]
theorem isPrimitivePythagorean_220_21_221 : IsPrimitivePythagorean 220 21 221 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨110, rfl⟩, by norm_num⟩

/-- Positivity excludes the degenerate triple $(0, 1, 1)$. -/
@[category test, AMS 11]
theorem not_isPrimitivePythagorean_0_1_1 : ¬ IsPrimitivePythagorean 0 1 1 :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- **Terai's conjecture on primitive Pythagorean triples** [Te93, Te14]. For every primitive
Pythagorean triple $(a, b, c)$ with $a$ even, the exponential Diophantine equation
$x^2 + b^y = c^z$ has the unique positive integer solution $(x, y, z) = (a, 2, 2)$. -/
@[category research open, AMS 11]
theorem terai_pythagorean (a b c x y z : ℕ) (hppt : IsPrimitivePythagorean a b c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 2 + b ^ y = c ^ z ↔ x = a ∧ y = 2 ∧ z = 2 := by
  sorry

/-- For every primitive Pythagorean triple $(a, b, c)$ with $c \equiv 5 \pmod{8}$, every positive
integer solution $(x, y, z)$ to $x^2 + b^y = c^z$ satisfies $\gcd(x, b) = 1$, $\gcd(x, c) = 1$,
$y \equiv 2 \pmod{4}$, and $z \equiv 2 \pmod{4}$ [Xi26, Theorem 2.1] (formalised as
`TeraiConjectureChallenge.chal_thm_parity_lock_5mod8` in `PALOMAR-2026-12-25-000208`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000208&version=1"]
theorem terai_pythagorean.variants.parity_lock_five_mod_eight
    (a b c x y z : ℕ) (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hsol : x ^ 2 + b ^ y = c ^ z) :
    x.Coprime b ∧ x.Coprime c ∧ y % 4 = 2 ∧ z % 4 = 2 := by
  sorry

/-- For every primitive Pythagorean triple $(a, b, c)$ with $c \equiv 5 \pmod{8}$, the equation
$x^2 + b^2 = c^z$ in positive integers $(x, z)$ holds if and only if $(x, z) = (a, 2)$, and
$x^2 + b^y = c^2$ in positive integers $(x, y)$ holds if and only if $(x, y) = (a, 2)$
[Xi26, Proposition 3.2] (combining `TeraiConjectureChallenge.chal_prop_y_eq_two` and
`TeraiConjectureChallenge.chal_prop_z_eq_two` in `PALOMAR-2026-12-25-000208`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000208&version=1"]
theorem terai_pythagorean.variants.exponent_two_five_mod_eight
    (a b c x y z : ℕ) (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x ^ 2 + b ^ 2 = c ^ z ↔ x = a ∧ z = 2) ∧
      (x ^ 2 + b ^ y = c ^ 2 ↔ x = a ∧ y = 2) := by
  sorry

/-- For every primitive Pythagorean triple $(a, b, c)$ with $c \equiv 5 \pmod{8}$ whose odd leg has
at most two distinct prime factors ($b = p^\alpha q^\beta$ with $p, q$ prime, $\alpha \ge 1$,
$\beta \ge 0$), the equation $x^2 + b^y = c^6$ has no positive integer solutions $(x, y)$
[Xi26, Propositions 3.2 and 4.2] (combining
`TeraiConjectureChallenge.chal_prop_radical_omega_b_le_two` with
`TeraiConjectureChallenge.chal_prop_z_eq_six` to discharge its `RadicalNonDegenerate` hypothesis in
`PALOMAR-2026-12-25-000208`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000208&version=1"]
theorem terai_pythagorean.variants.z_ne_six_five_mod_eight_two_prime_powers
    (a b c p q α β x y : ℕ) (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hp : p.Prime) (hq : q.Prime) (hα : 1 ≤ α) (hb : b = p ^ α * q ^ β)
    (hx : 0 < x) (hy : 0 < y) :
    x ^ 2 + b ^ y ≠ c ^ 6 := by
  sorry

/-- Specialized primitive prime divisor theorem of Bilu, Hanrot, and Voutier
[BHV01, Theorems 1.1 and 1.3]: for coprime positive integers $d_0 < c_0$ of opposite parity with
$c_0^2 + d_0^2 \ge 5$ and every odd $k \ge 5$, the Lucas number
$U_{4k}(-2d_0, c_0^2 + d_0^2)$ has a prime divisor dividing no earlier positive term
(matching `TeraiConjectureChallenge.BHVLucas4kSpec` in `PALOMAR-2026-12-25-000208`). -/
@[category research solved, AMS 11]
theorem bhv_lucas_4k (c₀ d₀ k : ℕ) (hd₀ : 0 < d₀) (hlt : d₀ < c₀)
    (hcop : c₀.Coprime d₀) (hodd : Odd (c₀ + d₀)) (hc : 5 ≤ c₀ ^ 2 + d₀ ^ 2)
    (hk : 5 ≤ k) (hk_odd : Odd k) :
    ∃ q : ℕ, q.Prime ∧
      (q : ℤ) ∣ LucasSequence.U (-2 * (d₀ : ℤ)) (c₀ ^ 2 + d₀ ^ 2 : ℤ) (4 * k) ∧
      ∀ m : ℕ, 1 ≤ m → m < 4 * k →
        ¬ ((q : ℤ) ∣ LucasSequence.U (-2 * (d₀ : ℤ)) (c₀ ^ 2 + d₀ ^ 2 : ℤ) m) := by
  sorry

/-- Terai's conjecture holds for every primitive Pythagorean triple $(a, b, c)$ with
$c \equiv 5 \pmod{8}$ whose odd leg has at most two distinct prime factors ($b = p^\alpha q^\beta$
with $p, q$ prime, $\alpha \ge 1$, $\beta \ge 0$) [Xi26, Theorem 1.2], generalizing the
prime-power-leg case ($\beta = 0$) of Cao and Dong [CD98] (formalised as
`TeraiConjectureChallenge.chal_thm2_omega_b_le_two_terai` assuming
`TeraiConjectureChallenge.BHVLucas4kSpec` in `PALOMAR-2026-12-25-000208`). -/
@[category research solved, AMS 11,
  conditional formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000208&version=1"
    assuming bhv_lucas_4k]
theorem terai_pythagorean.variants.five_mod_eight_two_prime_powers
    (a b c p q α β x y z : ℕ) (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hp : p.Prime) (hq : q.Prime) (hα : 1 ≤ α) (hb : b = p ^ α * q ^ β)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 2 + b ^ y = c ^ z ↔ x = a ∧ y = 2 ∧ z = 2 := by
  sorry

/-- Terai's conjecture holds for every primitive Pythagorean triple $(a, b, c)$ whose hypotenuse is
a prime power $c = q^\gamma \equiv 5 \pmod{8}$ ($q$ prime, $\gamma \ge 1$)
[CD98; Xi26, Corollary 1.4] (formalised as
`TeraiConjectureChallenge.chal_cor4_prime_power_c_terai` assuming
`TeraiConjectureChallenge.BHVLucas4kSpec` in `PALOMAR-2026-12-25-000208`). -/
@[category research solved, AMS 11,
  conditional formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000208&version=1"
    assuming bhv_lucas_4k]
theorem terai_pythagorean.variants.five_mod_eight_prime_power_hypotenuse
    (a b c q γ x y z : ℕ) (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hq : q.Prime) (hγ : 1 ≤ γ) (hc : c = q ^ γ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 2 + b ^ y = c ^ z ↔ x = a ∧ y = 2 ∧ z = 2 := by
  sorry

end TeraiPythagorean
