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
# Bugeaud Collection of Conjectures and Open Questions: Powers of $3/2$ and Waring's Problem

Chapter 10 of [Bug12] collects open questions on distribution modulo one. This file formalizes
Problem 10.13 on the exceptions to $\lVert (3/2)^n \rVert \ge (3/4)^n$, Mahler's finiteness
theorem, and the closely related Dickson--Pillai inequality for the ideal Waring theorem.

*References:*
  - [Bug12] Bugeaud, Yann. "Distribution modulo one and Diophantine approximation."
    Vol. 193. Cambridge University Press, 2012. Chapter 10, Problem 10.13.
  - [Dic36] Dickson, Leonard Eugene. "The Waring problem and its generalizations."
    Bulletin of the American Mathematical Society 42.12 (1936): 833-842.
  - [KW90] Kubina, Jeffrey M., and Marvin C. Wunderlich. "Extending Waring's conjecture to
    $471{,}600{,}000$." Mathematics of Computation 55.192 (1990): 815-820.
  - [Mah57] Mahler, Kurt. "On the fractional parts of the powers of a rational number. II."
    Mathematika 4.2 (1957): 122-124.
  - [Pil36] Pillai, Subbayya Sivasankaranarayana. "On Waring's problem."
    Journal of the Indian Mathematical Society (N.S.) 2 (1936): 16-44.
-/

@[expose] public section

namespace Bugeaud13

/--
Problem 10.13 (strong conjecture / exact exception threshold).
For every integer $n \ge 8$,
$$\lVert (3/2)^n \rVert \ge (3/4)^n,$$
where $\lVert \cdot \rVert$ denotes the distance to the nearest integer.

Bugeaud [Bug12, Problem 10.13] asks for an upper bound on the number of positive integers $n$
such that $\lVert (3/2)^n \rVert < (3/4)^n$. Computations by Kubina and Wunderlich [KW90] verify
that the only positive integer exceptions up to $471{,}600{,}000$ are $n \in \{1, 2, 3, 4, 7\}$.
-/
@[category research open, AMS 11]
theorem problem_10_13 (n : ℕ) (hn : 8 ≤ n) :
    (3 / 4 : ℝ) ^ n ≤ distToNearestInt ((3 / 2 : ℝ) ^ n) := by
  sorry

/--
Mahler [Mah57] proved using Ridout's $p$-adic extension of Roth's theorem that there are only
finitely many positive integers $n$ satisfying $\lVert (3/2)^n \rVert < (3/4)^n$.
-/
@[category research solved, AMS 11]
theorem problem_10_13.variants.mahler_finite :
    Set.Finite {n : ℕ | 1 ≤ n ∧ distToNearestInt ((3 / 2 : ℝ) ^ n) < (3 / 4 : ℝ) ^ n} := by
  sorry

/--
The Dickson--Pillai inequality for the ideal Waring theorem [Dic36, Pil36]: for every integer
$k \ge 1$,
$$(3^k \bmod 2^k) + \lfloor 3^k / 2^k \rfloor \le 2^k.$$
This condition implies Euler's ideal formula $g(k) = 2^k + \lfloor (3/2)^k \rfloor - 2$ in
Waring's problem.
-/
@[category research open, AMS 11]
theorem problem_10_13.variants.dickson_pillai (k : ℕ) (hk : 1 ≤ k) :
    3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k := by
  sorry

/--
Fractional-part form of the Dickson--Pillai inequality: for every integer $k \ge 2$,
$$\{(3/2)^k\} \le 1 - (3/4)^k.$$
(For $k = 1$, $\{3/2\} = 1/2 > 1/4 = 1 - 3/4$.)
-/
@[category research open, AMS 11]
theorem problem_10_13.variants.fract (k : ℕ) (hk : 2 ≤ k) :
    Int.fract ((3 / 2 : ℝ) ^ k) ≤ 1 - (3 / 4 : ℝ) ^ k := by
  sorry

/--
Sanity check: for all $k \ge 1$, the strict natural-number Dickson--Pillai inequality
$(3^k \bmod 2^k) + \lfloor 3^k / 2^k \rfloor < 2^k$ is equivalent to the fractional-part bound
$\{(3/2)^k\} \le 1 - (3/4)^k$.
-/
@[category test, AMS 11]
theorem strict_dickson_pillai_iff_fract (k : ℕ) (hk : 1 ≤ k) :
    3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k ↔
      Int.fract ((3 / 2 : ℝ) ^ k) ≤ 1 - (3 / 4 : ℝ) ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcast : ((3 ^ k / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k + ((3 ^ k % 2 ^ k : ℕ) : ℝ) =
      (3 : ℝ) ^ k := by
    have hmod : (3 ^ k / 2 ^ k) * 2 ^ k + 3 ^ k % 2 ^ k = 3 ^ k := by
      rw [mul_comm]; exact Nat.div_add_mod (3 ^ k) (2 ^ k)
    exact_mod_cast hmod
  have hdiv : ⌊(3 / 2 : ℝ) ^ k⌋ = ((3 ^ k / 2 ^ k : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, div_pow]
    have hlt_r : ((3 ^ k % 2 ^ k : ℕ) : ℝ) < (2 : ℝ) ^ k := by
      exact_mod_cast Nat.mod_lt (3 ^ k) (Nat.two_pow_pos k)
    push_cast
    constructor
    · rw [le_div_iff₀ h2, ← hcast]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · rw [div_lt_iff₀ h2, add_mul, one_mul, ← hcast]; exact (add_lt_add_iff_left _).mpr hlt_r
  have hfr : Int.fract ((3 / 2 : ℝ) ^ k) = ((3 ^ k % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    rw [Int.fract, hdiv, Int.cast_natCast, div_pow, eq_div_iff h2.ne', sub_mul,
      div_mul_cancel₀ _ h2.ne']
    linarith
  have hrem_pos : 0 < 3 ^ k % 2 ^ k := by
    by_contra h0
    have hdvd : 2 ^ k ∣ 3 ^ k := Nat.dvd_of_mod_eq_zero (by omega)
    have h2dvd : 2 ∣ 3 ^ k := dvd_trans (dvd_pow_self 2 (by omega)) hdvd
    have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
    have : 2 ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using h2dvd)
    omega
  have hfr_pos : (0 : ℝ) < Int.fract ((3 / 2 : ℝ) ^ k) := by
    rw [hfr]; positivity
  have hfr_lt : Int.fract ((3 / 2 : ℝ) ^ k) < 1 := Int.fract_lt_one _
  have h34 : (1 - (3 / 4 : ℝ) ^ k) * (2 : ℝ) ^ k = (2 : ℝ) ^ k - (3 / 2 : ℝ) ^ k := by
    rw [sub_mul, one_mul, div_pow, div_pow]
    have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [h4eq, div_mul_eq_mul_div, mul_div_mul_right _ _ h2.ne']
  have hq : (3 / 2 : ℝ) ^ k = ((3 ^ k / 2 ^ k : ℕ) : ℝ) + Int.fract ((3 / 2 : ℝ) ^ k) := by
    have h := Int.floor_add_fract ((3 / 2 : ℝ) ^ k)
    rw [hdiv, Int.cast_natCast] at h
    exact h.symm
  rw [hfr, div_le_iff₀ h2, h34, hq]
  constructor
  · intro h
    have hle : ((3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hle
    linarith
  · intro h
    have hlt : ((3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hlt

/--
Sanity check: $n = 7$ is indeed an exception to $\lVert (3/2)^n \rVert \ge (3/4)^n$, since
$(3/2)^7 = 2187/128 = 17 + 11/128$ and $11/128 < 2187/16384 = (3/4)^7$, showing that $n \ge 8$
in `problem_10_13` is sharp.
-/
@[category test, AMS 11]
theorem exception_seven : distToNearestInt ((3 / 2 : ℝ) ^ 7) < (3 / 4 : ℝ) ^ 7 := by
  have hround : round ((3 / 2 : ℝ) ^ 7) = 17 := by
    rw [round_eq]
    norm_num [Int.floor_eq_iff]
  simp only [distToNearestInt, hround]
  norm_num

end Bugeaud13
