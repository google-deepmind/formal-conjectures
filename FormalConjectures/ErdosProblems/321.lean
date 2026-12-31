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
# Erdős Problem 321

*References:*
- [erdosproblems.com/320](https://www.erdosproblems.com/320)
- [erdosproblems.com/321](https://www.erdosproblems.com/321)
- [ErGr80] Erdős, P. and Graham, R., _Old and new problems and results in combinatorial number
  theory_. Monographies de L'Enseignement Mathématique (1980).
- [BGMS25] Bettin, S., Grenié, L., Molteni, G. and Sanna, C., _A lower bound for the number of
  Egyptian fractions_. arXiv:2509.10030 (2025).
- [BlEr75] Bleicher, M. N. and Erdős, P., _The number of distinct subsums of $\sum_{1}^{N}\,1/i$_.
  Math. Comp. (1975), 29-42.
- [BlEr76b] Bleicher, Michael N. and Erdős, Paul, _Denominators of Egyptian fractions. II_.
  Illinois J. Math. (1976), 598-613.
-/

@[expose] public section

open Filter Real

open scoped Finset

namespace Erdos321

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums
$\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$.
-/
noncomputable def R (N : ℕ) : ℕ :=
  sSup { #A | (A) (_ : A ⊆ Finset.Icc 1 N)
      (_ : Set.InjOn (fun (S : Finset ℕ) ↦ ∑ n ∈ S, (1 : ℚ) / n) A.powerset) }

/--
Let $S(N)$ be the number of distinct values of $\sum_{n \in A} \frac{1}{n}$ as $A$ ranges over
all subsets of $\{1, ..., N\}$ (see [erdosproblems.com/320]).
-/
noncomputable def S (N : ℕ) : ℕ :=
  #((Finset.Icc 1 N).powerset.image (fun (A : Finset ℕ) ↦ ∑ n ∈ A, (1 : ℚ) / n))

/-- Every real number falls below $3/2$ after finitely many applications of `Real.log`:
while $x \ge 3/2$, $\log x \le x - 1$. -/
@[category API, AMS 11]
theorem exists_iterate_log_lt (x : ℝ) : ∃ k, log^[k] x < 3 / 2 := by
  suffices h : ∀ n : ℕ, ∀ x : ℝ, x ≤ n → ∃ k, log^[k] x < 3 / 2 from h _ x (Nat.le_ceil x)
  intro n
  induction n with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    push_cast at hx
    linarith
  | succ n ih =>
    intro x hx
    by_cases h : x < 3 / 2
    · exact ⟨0, h⟩
    · have h : 3 / 2 ≤ x := not_lt.mp h
      have hlog := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
      obtain ⟨k, hk⟩ := ih (log x) (by push_cast at hx; linarith)
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/--
The cut-off for the iterated logarithm: the least $K$ with $\log_K N < 3/2$, where $\log_i$ is
the $i$-fold iterated logarithm. Every iterate $\log_j N$ with $j < K$ is at least $3/2$, so the
last factor kept in a product over $3 \le j < K$ lies in $[3/2, e^{3/2})$: it is $O(1)$, as the
estimate in [erdosproblems.com/320] requires. This is the stopping rule of [BGMS25, Theorem 1],
which assumes $\log_k N \ge 3/2$.
-/
noncomputable def cutoff (N : ℕ) : ℕ := sInf { k | log^[k] (N : ℝ) < 3 / 2 }

@[category API, AMS 11]
theorem iterate_log_cutoff_lt (N : ℕ) : log^[cutoff N] (N : ℝ) < 3 / 2 :=
  Nat.sInf_mem (exists_iterate_log_lt (N : ℝ))

@[category API, AMS 11]
theorem le_iterate_log_of_lt_cutoff {N j : ℕ} (hj : j < cutoff N) :
    3 / 2 ≤ log^[j] (N : ℝ) := by
  by_contra h
  exact Nat.notMem_of_lt_sInf hj (not_le.mp h)

@[category test, AMS 11]
theorem cutoff_one : cutoff 1 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (by norm_num))

/-- The estimate for $R(N)$: $\frac{N}{\log N}\prod_{3 \le j < K} \log_j N$, with $K$ the
`cutoff`. -/
noncomputable def erdos_321.answer (N : ℕ) : ℝ :=
  N / log N * ∏ j ∈ Finset.Ico 3 (cutoff N), log^[j] (N : ℝ)

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums
$\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. What is $R(N)$?

It is now known that $R(N)\asymp \log S(N) \asymp \frac{N}{\log N}\prod_{j=3}^k \log_j N$
where $k$ is such that $\log_k N = O(1)$. The lower bound is implicit in work of Bettin, Grenié,
Molteni, and Sanna [BGMS25]. The upper bound was proved by GPT 5.6 Sol (prompted by Young, Zhu,
and Luo); see [erdosproblems.com/320] for more details.

The statement is split into its two bounds below.
-/
@[category research solved, question value, AMS 11]
theorem erdos_321 :
    (fun N ↦ (R N : ℝ)) =Θ[atTop] erdos_321.answer := by
  sorry

/-- The lower bound, implicit in [BGMS25]. -/
@[category research solved, AMS 11]
theorem erdos_321.parts.i :
    erdos_321.answer =O[atTop] fun N ↦ (R N : ℝ) := by
  sorry

/-- The upper bound, proved by GPT 5.6 Sol (prompted by Young, Zhu, and Luo); see
[erdosproblems.com/320]. -/
@[category research solved, AMS 11]
theorem erdos_321.parts.ii :
    (fun N ↦ (R N : ℝ)) =O[atTop] erdos_321.answer := by
  sorry

/--
Let $R(N)$ be the maximal such size. Results of Bleicher and Erdős from [BlEr75] and [BlEr76b] imply that
$$
\frac{N}{\log N} \prod_{i=3}^{k} \log_i N \le R(N),
$$
valid for any $k \ge 4$ with $\log_k N \ge k$ and any $r \ge 1$ with $\log_{2r} N \ge 1$. (In these bounds $\log_i n$ denotes the $i$-fold iterated logarithm.)

Since `Real.log` is defined on all of $\mathbb{R}$, the condition $\log_k N \ge k$ is
formalised together with $\log_i N \ge 1$ for all $i < k$; for the genuine iterated
logarithm the latter follows from the former, and it ensures that every intermediate iterate
is positive.
-/
@[category research solved, AMS 11]
theorem erdos_321.variants.lower (N k : ℕ) (hk : 4 ≤ k) (hpos : ∀ i < k, 1 ≤ log^[i] N)
    (hkN : k ≤ log^[k] N) :
    N / log N * ∏ i ∈ Finset.Icc 3 k, (log^[i] N) ≤ R N := by
  sorry

/--
Let $R(N)$ be the maximal such size. Results of Bleicher and Erdős from [BlEr75] and [BlEr76b] imply that
$$
R(N) \le \frac{1}{\log 2} \log_r N \left( \frac{N}{\log N} \prod_{i=3}^{r} \log_i N \right),
$$
valid for any $k \ge 4$ with $\log_k N \ge k$ and any $r \ge 1$ with $\log_{2r} N \ge 1$. (In these bounds $\log_i n$ denotes the $i$-fold iterated logarithm.)

Since `Real.log` is defined on all of $\mathbb{R}$, the condition $\log_{2r} N \ge 1$ is
formalised as $\log_i N \ge 1$ for all $i \le 2r$, which is equivalent to it for the
genuine iterated logarithm and ensures that every intermediate iterate is positive.
-/
@[category research solved, AMS 11]
theorem erdos_321.variants.upper (N r : ℕ) (hr : 1 ≤ r) (hrN : ∀ i ≤ 2 * r, 1 ≤ log^[i] N) :
    R N ≤ 1 / log 2 * log^[r] N * N / log N * ∏ i ∈ Finset.Icc 3 r, (log^[i] N) := by
  sorry

/-- It is trivial that $2^{R(N)}\leq S(N)$, where $S(N)$ is defined in [erdosproblems.com/320]. -/
@[category textbook, AMS 11]
theorem erdos_321.variants.pow_r_le_s (N : ℕ) :
    2 ^ R N ≤ S N := by
  sorry

end Erdos321
