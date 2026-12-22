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
# Mahler's problem on irrational algebraic numbers in the Cantor set

In his 1984 paper *Some suggestions for further research* [Ma84, §2], Kurt Mahler asked:
"How close can irrational elements of Cantor's set be approximated by rational numbers?
In particular, are there any irrational algebraic numbers in Cantor's set?"

Let $C \subseteq [0, 1]$ denote the classical middle-third Cantor set, consisting of all real
numbers admitting a base-$3$ expansion using only the digits $0$ and $2$:
$$C = \left\{ \sum_{n=0}^{\infty} \frac{a_n}{3^{n+1}} \;\middle|\; a_n \in \{0, 2\}
  \text{ for all } n \in \mathbb{N} \right\}.$$

The problem of whether $C$ contains any irrational algebraic number remains completely open
(even for quadratic irrationals). The prevailing conjecture is that every irrational element
of $C$ is transcendental.

## References
* [Ma84] K. Mahler, *Some suggestions for further research*,
  Bull. Austral. Math. Soc. 29 (1984), no. 1, 101–108.
* [Bu12] Y. Bugeaud, *Distribution Modulo One and Diophantine Approximation*,
  Cambridge Tracts in Mathematics 193, Cambridge University Press (2012).
-/

@[expose] public section

namespace MahlerCantorSet

/-- The classical middle-third Cantor set $C \subseteq [0, 1]$, defined as the set of real numbers
admitting a base-$3$ expansion using only the digits $0$ and $2$:
$$C = \left\{ \sum_{n=0}^{\infty} \frac{a_n}{3^{n+1}} \;\middle|\; a : \mathbb{N} \to \mathbb{N},\;
  \forall n,\; a_n = 0 \vee a_n = 2 \right\}.$$ -/
def cantorSet : Set ℝ :=
  {x : ℝ | ∃ a : ℕ → ℕ, (∀ n, a n = 0 ∨ a n = 2) ∧ x = ∑' n : ℕ, (a n : ℝ) / 3 ^ (n + 1)}

/-- The series $\sum_{n=0}^{\infty} \frac{2}{3^{n+1}}$ is summable and equals $1$. -/
@[category API, AMS 11]
theorem tsum_two_div_three_pow : ∑' n : ℕ, (2 : ℝ) / 3 ^ (n + 1) = 1 := by
  have h : (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) = fun n => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
    ext n
    rw [pow_succ', one_div, inv_pow]
    ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

/-- Any ternary digit sequence in $\{0, 2\}^{\mathbb{N}}$ yields a summable series. -/
@[category API, AMS 11]
theorem summable_cantor_term {a : ℕ → ℕ} (ha : ∀ n, a n = 0 ∨ a n = 2) :
    Summable (fun n : ℕ => (a n : ℝ) / 3 ^ (n + 1)) := by
  have hdom : Summable (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) := by
    have h : (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) = fun n => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
      ext n
      rw [pow_succ', one_div, inv_pow]
      ring
    rw [h]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (2 / 3 : ℝ)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  rcases ha n with h0 | h2
  · rw [h0]
    simp only [Nat.cast_zero, zero_div]
    positivity
  · rw [h2]
    norm_num

/-- $0$ belongs to the middle-third Cantor set. -/
@[category test, AMS 11]
theorem zero_mem_cantorSet : (0 : ℝ) ∈ cantorSet := by
  refine ⟨fun _ => 0, fun _ => Or.inl rfl, ?_⟩
  simp

/-- $1$ belongs to the middle-third Cantor set. -/
@[category test, AMS 11]
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  refine ⟨fun _ => 2, fun _ => Or.inr rfl, ?_⟩
  simpa using tsum_two_div_three_pow.symm

/-- $1/3$ belongs to the middle-third Cantor set (as $0.0\overline{2}_3$). -/
@[category test, AMS 11]
theorem one_third_mem_cantorSet : (1 / 3 : ℝ) ∈ cantorSet := by
  refine ⟨fun n => if n = 0 then 0 else 2, fun n => by dsimp only; split_ifs <;> simp, ?_⟩
  have ha : ∀ n, (if n = 0 then (0 : ℕ) else 2) = 0 ∨ (if n = 0 then (0 : ℕ) else 2) = 2 :=
    fun n => by split_ifs <;> simp
  rw [(summable_cantor_term ha).tsum_eq_zero_add]
  have htail : (fun n : ℕ => ((if n + 1 = 0 then (0 : ℕ) else 2 : ℕ) : ℝ) / 3 ^ (n + 1 + 1)) =
      fun n => (1 / 3 : ℝ) * ((2 : ℝ) / 3 ^ (n + 1)) := by
    ext n
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_ofNat]
    rw [pow_succ]
    ring
  rw [htail, tsum_mul_left, tsum_two_div_three_pow]
  norm_num

/-- $1/4$ belongs to the middle-third Cantor set (as $0.\overline{02}_3$), illustrating that $C$
contains rational numbers that are not endpoints of removed intervals. -/
@[category test, AMS 11]
theorem one_fourth_mem_cantorSet : (1 / 4 : ℝ) ∈ cantorSet := by
  let f : ℕ → ℝ := fun n => (((if n % 2 = 1 then (2 : ℕ) else 0 : ℕ) : ℝ) / 3 ^ (n + 1))
  refine ⟨fun n => if n % 2 = 1 then 2 else 0, fun n => by dsimp only; split_ifs <;> simp, ?_⟩
  change (1 / 4 : ℝ) = ∑' n : ℕ, f n
  have h0 : ∀ k : ℕ, f (2 * k) = 0 := fun k => by
    simp [f]
  have h1 : ∀ k : ℕ, f (2 * k + 1) = (2 / 9 : ℝ) * (1 / 9 : ℝ) ^ k := fun k => by
    have hm : (2 * k + 1) % 2 = 1 := by omega
    have hpow : (3 : ℝ) ^ (2 * k + 1 + 1) = 9 * 9 ^ k := by
      have he : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [he, pow_add, pow_mul]
      norm_num
      ring
    simp only [f, hm, ↓reduceIte, Nat.cast_ofNat, hpow, one_div, inv_pow]
    ring
  have heven : Summable (fun k : ℕ => f (2 * k)) := by
    simp_rw [h0]
    exact summable_zero
  have hodd : Summable (fun k : ℕ => f (2 * k + 1)) := by
    simp_rw [h1]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (2 / 9 : ℝ)
  rw [← tsum_even_add_odd heven hodd]
  have hsum0 : ∑' k : ℕ, f (2 * k) = 0 := by simp_rw [h0]; exact tsum_zero
  have hsum1 : ∑' k : ℕ, f (2 * k + 1) = 1 / 4 := by
    simp_rw [h1]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  rw [hsum0, hsum1, zero_add]

/-- The middle-third Cantor set is contained in $[0, 1]$. -/
@[category API, AMS 11]
theorem cantorSet_subset_Icc : cantorSet ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x ⟨a, ha, rfl⟩
  refine ⟨tsum_nonneg (fun n => by positivity), ?_⟩
  have hdom : Summable (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) := by
    have h : (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) = fun n => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
      ext n
      rw [pow_succ', one_div, inv_pow]
      ring
    rw [h]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (2 / 3 : ℝ)
  calc ∑' n : ℕ, (a n : ℝ) / 3 ^ (n + 1)
      ≤ ∑' n : ℕ, (2 : ℝ) / 3 ^ (n + 1) := by
        refine (summable_cantor_term ha).tsum_le_tsum (fun n => ?_) hdom
        rcases ha n with h0 | h2
        · rw [h0]; simp only [Nat.cast_zero, zero_div]; positivity
        · rw [h2]; norm_num
    _ = 1 := tsum_two_div_three_pow

/-- $1/2$ does not belong to the middle-third Cantor set (it lies in the removed open middle
third $(1/3, 2/3)$). -/
@[category test, AMS 11]
theorem one_half_not_mem_cantorSet : (1 / 2 : ℝ) ∉ cantorSet := by
  rintro ⟨a, ha, hx⟩
  rw [(summable_cantor_term ha).tsum_eq_zero_add] at hx
  have htail_nonneg : 0 ≤ ∑' n : ℕ, (a (n + 1) : ℝ) / 3 ^ (n + 1 + 1) :=
    tsum_nonneg (fun n => by positivity)
  have htail_le : ∑' n : ℕ, (a (n + 1) : ℝ) / 3 ^ (n + 1 + 1) ≤ 1 / 3 := by
    have hshift : (fun n : ℕ => (a (n + 1) : ℝ) / 3 ^ (n + 1 + 1)) =
        fun n => (1 / 3 : ℝ) * ((a (n + 1) : ℝ) / 3 ^ (n + 1)) := by
      ext n
      rw [pow_succ]
      ring
    rw [hshift, tsum_mul_left]
    have hmem : (∑' n : ℕ, (a (n + 1) : ℝ) / 3 ^ (n + 1)) ∈ cantorSet :=
      ⟨fun n => a (n + 1), fun n => ha (n + 1), rfl⟩
    have hle1 : (∑' n : ℕ, (a (n + 1) : ℝ) / 3 ^ (n + 1)) ≤ 1 :=
      (cantorSet_subset_Icc hmem).2
    linarith
  rcases ha 0 with h0 | h2
  · rw [h0] at hx
    norm_num at hx
    linarith
  · rw [h2] at hx
    norm_num at hx
    linarith

/-- **Mahler's Cantor set problem** [Ma84, §2]: Does the middle-third Cantor set contain any
irrational algebraic number?

The prevailing conjecture is that the answer is no, i.e., every irrational element of the
middle-third Cantor set is transcendental. -/
@[category research open, question, AMS 11]
theorem mahler_cantor_set_problem :
    ∃ x ∈ cantorSet, Irrational x ∧ IsAlgebraic ℚ x := by
  sorry

end MahlerCantorSet
