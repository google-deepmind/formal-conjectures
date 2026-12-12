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
Problem 10.13 on bounding the number of positive exponents $n$ with
$\lVert (3/2)^n \rVert < (3/4)^n$, a stronger $n \ge 8$ threshold conjecture, and the closely
related Dickson--Pillai inequality for the ideal Waring theorem.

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

def problem_10_13.answer : ℕ := sorry

/--
Problem 10.13. Give an upper bound for the number of positive integers $n$ such that
$$\lVert (3/2)^n \rVert < (3/4)^n,$$
where $\lVert \cdot \rVert$ denotes the distance to the nearest integer [Bug12, Problem 10.13].
Mahler [Mah57] proved using Ridout's $p$-adic extension of Roth's theorem that there are only
finitely many such positive integers $n$, but his proof is ineffective and does not yield an
explicit upper bound on their number.
-/
@[category research open, question value, AMS 11]
theorem problem_10_13 :
    {n : ℕ | 1 ≤ n ∧ distToNearestInt ((3 / 2 : ℝ) ^ n) < (3 / 4 : ℝ) ^ n}.encard ≤
      problem_10_13.answer := by
  sorry

/--
Strengthening of `problem_10_13`: for every integer $n \ge 8$,
$$\lVert (3/2)^n \rVert \ge (3/4)^n.$$
Together with the small exceptions $n \in \{1, 2, 3, 4, 7\}$, this would yield the exact bound
`5` for `problem_10_13`.
-/
@[category research open, AMS 11]
theorem problem_10_13.variants.ge_eight (n : ℕ) (hn : 8 ≤ n) :
    (3 / 4 : ℝ) ^ n ≤ distToNearestInt ((3 / 2 : ℝ) ^ n) := by
  sorry

/--
The Dickson--Pillai inequality for the ideal Waring theorem [Dic36, Pil36]: for every integer
$k \ge 1$,
$$(3^k \bmod 2^k) + \lfloor 3^k / 2^k \rfloor \le 2^k.$$
This condition implies Euler's ideal formula $g(k) = 2^k + \lfloor (3/2)^k \rfloor - 2$ in
Waring's problem, and was verified by Kubina and Wunderlich [KW90] for all
$1 \le k \le 471{,}600{,}000$.
-/
@[category research open, AMS 11]
theorem problem_10_13.variants.dickson_pillai (k : ℕ) (hk : 1 ≤ k) :
    3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k := by
  sorry

/--
Exact fractional-part form of the weak Dickson--Pillai inequality: for every integer $k \ge 1$,
$$\{(3/2)^k\} \le 1 - \frac{\lfloor (3/2)^k \rfloor}{2^k}.$$
-/
@[category research open, AMS 11]
theorem problem_10_13.variants.fract (k : ℕ) (hk : 1 ≤ k) :
    Int.fract ((3 / 2 : ℝ) ^ k) ≤ 1 - (⌊(3 / 2 : ℝ) ^ k⌋ : ℝ) / 2 ^ k := by
  sorry

/--
Sanity check: for all $k \in \mathbb{N}$, the natural-number Dickson--Pillai inequality
$(3^k \bmod 2^k) + \lfloor 3^k / 2^k \rfloor \le 2^k$ is equivalent to the fractional-part bound
$\{(3/2)^k\} \le 1 - \lfloor (3/2)^k \rfloor / 2^k$.
-/
@[category test, AMS 11]
theorem dickson_pillai_iff_fract (k : ℕ) :
    3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k ↔
      Int.fract ((3 / 2 : ℝ) ^ k) ≤ 1 - (⌊(3 / 2 : ℝ) ^ k⌋ : ℝ) / 2 ^ k := by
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
    exact ⟨by rw [le_div_iff₀ h2, ← hcast]; exact le_add_of_nonneg_right (Nat.cast_nonneg _),
      by rw [div_lt_iff₀ h2, add_mul, one_mul, ← hcast]; exact (add_lt_add_iff_left _).mpr hlt_r⟩
  have hfr : Int.fract ((3 / 2 : ℝ) ^ k) = ((3 ^ k % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    rw [Int.fract, hdiv, Int.cast_natCast, div_pow, eq_div_iff h2.ne', sub_mul,
      div_mul_cancel₀ _ h2.ne']
    linarith
  rw [hfr, hdiv, Int.cast_natCast, div_le_iff₀ h2, sub_mul, one_mul, div_mul_cancel₀ _ h2.ne']
  constructor
  · intro h
    have hle : ((3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h
    push_cast at hle; linarith
  · intro h
    have hle : ((3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by push_cast; linarith
    exact_mod_cast hle

/--
Sanity check: $n = 7$ is an exception to $\lVert (3/2)^n \rVert \ge (3/4)^n$, since
$(3/2)^7 = 2187/128 = 17 + 11/128$ and $11/128 < 2187/16384 = (3/4)^7$, showing that $n \ge 8$
in `problem_10_13.variants.ge_eight` is sharp.
-/
@[category test, AMS 11]
theorem exception_seven : distToNearestInt ((3 / 2 : ℝ) ^ 7) < (3 / 4 : ℝ) ^ 7 := by
  have hround : round ((3 / 2 : ℝ) ^ 7) = 17 := by
    rw [round_eq]
    norm_num [Int.floor_eq_iff]
  simp only [distToNearestInt, hround]
  norm_num

end Bugeaud13
