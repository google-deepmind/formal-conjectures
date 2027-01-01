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
# Sierpiński's $5/n$ Egyptian Fraction Conjecture

Analogously to the $4/n$ problem (`Erdos242.erdos_242` in `FormalConjectures.ErdosProblems.«242»`),
Wacław Sierpiński [Si56] conjectured in 1956 that each integer $n \ge 2$ admits positive integers
$x, y, z \ge 1$ satisfying $5 / n = 1 / x + 1 / y + 1 / z$ (see
`Erdos242.erdos_242.variants.schinzel_generalization` for Andrzej Schinzel's asymptotic
generalization to arbitrary numerators). Sieve methods due to William A. Webb [We70] and Robert C.
Vaughan [Va70] establish sublinear upper bounds on the count of unexpandable denominators $n \le N$,
implying natural density zero, yet Sierpiński's conjecture for all $n \ge 2$ remains open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Straus_conjecture#Generalizations)
- [Si56] W. Sierpiński (1956), *Mathesis* **65**, 16–32.
- [We70] W. A. Webb (1970), *Proc. Amer. Math. Soc.* **25**, 578–584.
- [Va70] R. C. Vaughan (1970), *Mathematika* **17**, 193–198.
-/

@[expose] public section

namespace SierpinskiEgyptianFractionConjecture

/-- `HasSierpinskiDecomposition n` holds when $5 / n = 1 / x + 1 / y + 1 / z$ for positive integers
$x, y, z \ge 1$. -/
def HasSierpinskiDecomposition (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
    (5 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

/-- Checks `HasSierpinskiDecomposition n` on small denominators $n = 2, 3, 4, 5$. -/
@[category test, AMS 11]
theorem sierpinski_small_cases :
    HasSierpinskiDecomposition 2 ∧ HasSierpinskiDecomposition 3 ∧
    HasSierpinskiDecomposition 4 ∧ HasSierpinskiDecomposition 5 := by
  refine ⟨⟨1, 1, 2, by omega, by omega, by omega, by norm_num⟩,
          ⟨1, 2, 6, by omega, by omega, by omega, by norm_num⟩,
          ⟨1, 5, 20, by omega, by omega, by omega, by norm_num⟩,
          ⟨2, 3, 6, by omega, by omega, by omega, by norm_num⟩⟩

/-- At $n = 1$, $5 / 1 = 5 > 1 + 1 + 1 = 3$, showing that `2 ≤ n` is sharp in
`sierpinski_egyptian_fraction_conjecture`. -/
@[category test, AMS 11]
theorem not_hasSierpinskiDecomposition_one :
    ¬ HasSierpinskiDecomposition 1 := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  have h1 : (1 : ℚ) / (x : ℚ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hx) (by positivity)
  have h2 : (1 : ℚ) / (y : ℚ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity)
  have h3 : (1 : ℚ) / (z : ℚ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hz) (by positivity)
  simp only [Nat.cast_one, div_one] at heq
  linarith

set_option linter.style.formal_proof_palomar false in
/-- **Webb–Vaughan Density Bound** [We70, Va70]: Denominators $n$ lacking a three-term unit-fraction
decomposition of $5 / n$ grow sublinearly up to $N$, hence have natural density $0$. -/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/55b698cef228cf9a08ed854adb76b810a23a7694/proofs/SierpinskiEgyptian_PaperLib/Bridge_SierpinskiEgyptian_PaperLib.lean"]
theorem sierpinski_counterexamples_hasDensity_zero :
    {n : ℕ | ¬ HasSierpinskiDecomposition n}.HasDensity 0 := by
  sorry

/-- **Sierpiński's $5 / n$ Conjecture** [Si56]: Each integer $n \ge 2$ admits positive integers
$x, y, z \ge 1$ satisfying $5 / n = 1 / x + 1 / y + 1 / z$. -/
@[category research open, AMS 11]
theorem sierpinski_egyptian_fraction_conjecture {n : ℕ} (hn : 2 ≤ n) :
    HasSierpinskiDecomposition n := by
  sorry

/-- Multiplicative scaling: if `HasSierpinskiDecomposition d` and `d ∣ n` with `0 < n`, then
`HasSierpinskiDecomposition n`. -/
@[category API, AMS 11]
theorem hasSierpinskiDecomposition_of_dvd {d n : ℕ} (hd : HasSierpinskiDecomposition d)
    (hdvd : d ∣ n) (hn : 0 < n) : HasSierpinskiDecomposition n := by
  obtain ⟨x, y, z, hx, hy, hz, heq⟩ := hd
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    simp [this] at hn
  refine ⟨x * k, y * k, z * k, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  push_cast
  calc (5 : ℚ) / (d * k) = ((5 : ℚ) / d) / k := by ring
    _ = (1 / x + 1 / y + 1 / z) / k := by rw [heq]
    _ = 1 / (x * k) + 1 / (y * k) + 1 / (z * k) := by ring

/-- Every integer $n \ge 2$ with $n \not\equiv 1 \pmod 5$ admits a Sierpiński decomposition. -/
@[category textbook, AMS 11]
theorem sierpinski_of_mod_five_ne_one {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 1) :
    HasSierpinskiDecomposition n := by
  have hmod : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hmod with h0 | h2 | h3 | h4
  · exact hasSierpinskiDecomposition_of_dvd sierpinski_small_cases.2.2.2
      (Nat.dvd_of_mod_eq_zero h0) (by omega)
  · set x := (2 * n + 1) / 5
    have hx5 : 5 * x = 2 * n + 1 := by omega
    have hx1 : 1 ≤ x := by omega
    refine ⟨x, x, n * x, hx1, hx1, by nlinarith, ?_⟩
    have hx5q : (5 : ℚ) * x = 2 * n + 1 := by exact_mod_cast hx5
    push_cast; field_simp; linear_combination hx5q
  · set x := (n + 2) / 5
    have hx5 : 5 * x = n + 2 := by omega
    have hx1 : 1 ≤ x := by omega
    refine ⟨x, n * x, n * x, hx1, by nlinarith, by nlinarith, ?_⟩
    have hx5q : (5 : ℚ) * x = n + 2 := by exact_mod_cast hx5
    push_cast; field_simp; linear_combination hx5q
  · set x := (n + 1) / 5
    have hx5 : 5 * x = n + 1 := by omega
    have hx1 : 1 ≤ x := by omega
    refine ⟨x, 2 * n * x, 2 * n * x, hx1, by nlinarith, by nlinarith, ?_⟩
    have hx5q : (5 : ℚ) * x = n + 1 := by exact_mod_cast hx5
    push_cast; field_simp; linear_combination 2 * hx5q

/-- Every integer $n \ge 2$ with $n \not\equiv 1 \pmod{60}$ admits a Sierpiński decomposition. -/
@[category textbook, AMS 11]
theorem sierpinski_of_mod_sixty_ne_one {n : ℕ} (hn : 2 ≤ n) (h60 : n % 60 ≠ 1) :
    HasSierpinskiDecomposition n := by
  by_cases h5 : n % 5 ≠ 1
  · exact sierpinski_of_mod_five_ne_one hn h5
  by_cases h2 : n % 2 = 0
  · exact hasSierpinskiDecomposition_of_dvd sierpinski_small_cases.1
      (Nat.dvd_of_mod_eq_zero h2) (by omega)
  by_cases h3 : n % 3 = 0
  · exact hasSierpinskiDecomposition_of_dvd sierpinski_small_cases.2.1
      (Nat.dvd_of_mod_eq_zero h3) (by omega)
  have hrem : n % 20 = 11 ∨ n % 60 = 41 := by omega
  rcases hrem with h11 | h41
  · set x := (n + 4) / 5
    set u := (n + 1) / 4
    have hx5 : 5 * x = n + 4 := by omega
    have hu4 : 4 * u = n + 1 := by omega
    have hx1 : 1 ≤ x := by omega
    have hu1 : 1 ≤ u := by omega
    have hnx1 : 1 ≤ n * x := by nlinarith
    refine ⟨x, x * u, n * x * u, hx1, by nlinarith, by nlinarith, ?_⟩
    have hx5q : (5 : ℚ) * x = n + 4 := by exact_mod_cast hx5
    have hu4q : (4 : ℚ) * u = n + 1 := by exact_mod_cast hu4
    push_cast; field_simp
    linear_combination (u : ℚ) * hx5q + hu4q
  · set x := (n + 4) / 5
    set v := x / 3
    set u := (3 * n + 1) / 4
    have hx5 : 5 * x = n + 4 := by omega
    have hv3 : 3 * v = x := by omega
    have hu4 : 4 * u = 3 * n + 1 := by omega
    have hx1 : 1 ≤ x := by omega
    have hv1 : 1 ≤ v := by omega
    have hu1 : 1 ≤ u := by omega
    have hnx1 : 1 ≤ n * x := by nlinarith
    refine ⟨x, u * v, n * x * u, hx1, by nlinarith, by nlinarith, ?_⟩
    have hx5q : (5 : ℚ) * x = n + 4 := by exact_mod_cast hx5
    have hv3q : (3 : ℚ) * v = x := by exact_mod_cast hv3
    have hu4q : (4 : ℚ) * u = 3 * n + 1 := by exact_mod_cast hu4
    push_cast; field_simp
    linear_combination (u : ℚ) * v * hx5q + (v : ℚ) * hu4q + (n : ℚ) * hv3q

end SierpinskiEgyptianFractionConjecture
