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
# Iterated harmonic numbers

*Reference:* [arxiv/2303.02832](https://arxiv.org/abs/2303.02832)
**Iterated harmonic numbers**
by *J Marshall Ash, Michael Ash, Rafael Ash, Ángel Plaza*

The paper sets $h_1(n) = \sum_{k=1}^{n} 1/k$ and, for every integer $j \ge 2$, defines
$$h_j(n) := \sum_{k=1}^{n} \frac{1}{k\,h_1(k)\,h_2(k)\cdots h_{j-1}(k)}.$$
It notes that $h_j(1) = 1$ for every $j \ge 1$, and conjectures that for each $j \ge 2$
the only $j$th iterated harmonic number that is an integer is $h_j(1)$.

## Formalisation

The denominator of the $k$-th summand is $D_j(k) = k\,h_1(k)\cdots h_{j-1}(k)$, defined
recursively by $D_0(k) = 1$ and $D_{j+1}(k) = D_j(k)\,h_j(k)$. The index $0$ is an
auxiliary starting point that is not in the paper: it gives $D_1(k) = k$, so that
`iteratedHarmonic 1 n` is $h_1(n)$. Then `iteratedHarmonic j n` is
$h_j(n) = \sum_{k=1}^{n} 1/D_j(k)$.

`iteratedHarmonicDenom_eq_prod` recovers $D_{j+1}(k) = k\,h_1(k)\cdots h_j(k)$ and
`iteratedHarmonic_eq_sum` recovers the displayed formula for $h_{j+1}(n)$. The lemma
`iteratedHarmonic_one` records $h_j(1) = 1$. The conjecture itself is only stated.
-/

@[expose] public section

namespace Arxiv.«2303.02832»

/-- The denominator $D_j(k) = k\,h_1(k)\cdots h_{j-1}(k)$ of the $k$-th summand in the
definition of the $j$-th iterated harmonic number, given by $D_0(k) = 1$ and
$D_{j+1}(k) = D_j(k)\,h_j(k)$.

The index $j = 0$ is not part of the paper; it is the starting point of the recursion and
gives $D_1(k) = D_0(k)\,h_0(k) = k$. -/
def iteratedHarmonicDenom : ℕ → ℕ → ℚ
  | 0, _ => 1
  | j + 1, k =>
      iteratedHarmonicDenom j k * ∑ m ∈ Finset.Icc 1 k, 1 / iteratedHarmonicDenom j m

/-- The $j$-th iterated harmonic number
$h_j(n) = \sum_{k=1}^{n} \frac{1}{k\,h_1(k)\cdots h_{j-1}(k)}$, with $h_1(n) = \sum_{k=1}^{n} 1/k$.

The paper defines $h_j$ for $j \ge 1$. Here $j = 0$ gives the auxiliary sequence
$h_0(n) = n$ that the recursion for `iteratedHarmonicDenom` starts from. -/
def iteratedHarmonic (j n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, 1 / iteratedHarmonicDenom j k

/-- The denominator satisfies $D_{j+1}(k) = k\,h_1(k)\cdots h_j(k)$, which is the
denominator of the $k$-th summand in the paper's formula for $h_{j+1}(n)$. -/
@[category API, AMS 11]
lemma iteratedHarmonicDenom_eq_prod (j k : ℕ) :
    iteratedHarmonicDenom (j + 1) k = k * ∏ i ∈ Finset.Ico 1 (j + 1), iteratedHarmonic i k := by
  induction j with
  | zero =>
    have hsum : (∑ m ∈ Finset.Icc 1 k, (1 : ℚ)) = k := by
      rw [Finset.sum_const, Nat.card_Icc]
      norm_num
    simp [iteratedHarmonicDenom, iteratedHarmonic, hsum]
  | succ j ihj =>
    have h : iteratedHarmonicDenom (j + 1 + 1) k =
        iteratedHarmonicDenom (j + 1) k * iteratedHarmonic (j + 1) k := rfl
    rw [h, ihj]
    rw [show (∏ i ∈ Finset.Ico 1 (j + 1 + 1), iteratedHarmonic i k) =
        (∏ i ∈ Finset.Ico 1 (j + 1), iteratedHarmonic i k) * iteratedHarmonic (j + 1) k from
      Finset.prod_Ico_succ_top (by omega) _]
    ring

/-- The paper's formula for the iterated harmonic numbers: for every $j$,
$$h_{j+1}(n) = \sum_{k=1}^{n} \frac{1}{k\,h_1(k)\cdots h_j(k)}.$$ -/
@[category API, AMS 11]
lemma iteratedHarmonic_eq_sum (j n : ℕ) :
    iteratedHarmonic (j + 1) n =
      ∑ k ∈ Finset.Icc 1 n, 1 / (k * ∏ i ∈ Finset.Ico 1 (j + 1), iteratedHarmonic i k) := by
  rw [iteratedHarmonic]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedHarmonicDenom_eq_prod]

/-- The denominator at $k = 1$ is $1$. -/
@[category API, AMS 11]
lemma iteratedHarmonicDenom_one (j : ℕ) : iteratedHarmonicDenom j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ihj =>
    rw [iteratedHarmonicDenom]
    simp [ihj]

/-- Every iterated harmonic number evaluated at $1$ equals $1$: $h_j(1) = 1$. -/
@[category API, AMS 11]
lemma iteratedHarmonic_one (j : ℕ) : iteratedHarmonic j 1 = 1 := by
  rw [iteratedHarmonic]
  simp [iteratedHarmonicDenom_one]

/-- The second denominator increases by one at each iteration. -/
@[category API, AMS 11]
lemma iteratedHarmonicDenom_two (j : ℕ) :
    iteratedHarmonicDenom j 2 = (j : ℚ) + 1 := by
  induction j with
  | zero => simp [iteratedHarmonicDenom]
  | succ j ih =>
    have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [iteratedHarmonicDenom, hI, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      iteratedHarmonicDenom_one, ih]
    have h : (j : ℚ) + 1 ≠ 0 := by positivity
    rw [div_one, mul_add, mul_one, mul_one_div, div_self h, Nat.cast_succ]

/-- The value at $2$ is $1 + 1/(j+1)$, including the auxiliary order $0$. -/
@[category API, AMS 11]
lemma iteratedHarmonic_two (j : ℕ) :
    iteratedHarmonic j 2 = 1 + 1 / ((j : ℚ) + 1) := by
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [iteratedHarmonic, hI, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    iteratedHarmonicDenom_one, iteratedHarmonicDenom_two, div_one]

/--
**Conjecture** (Ash, Ash, Ash and Plaza): for every $j \ge 2$,
the only $j$th iterated harmonic number that is an integer is $h_j(1) = 1$.
Equivalently, for positive $n$, the number $h_j(n)$ is an integer if and only if $n = 1$.

The hypothesis `1 ≤ n` restricts to the positive integers, as in the paper. Without it the
statement fails at $n = 0$, where the empty sum $h_j(0)$ is the integer $0$.
-/
@[category research open, AMS 11]
theorem iteratedHarmonic_intCast_iff (j n : ℕ) (hj : 2 ≤ j) (hn : 1 ≤ n) :
    (∃ m : ℤ, iteratedHarmonic j n = (m : ℚ)) ↔ n = 1 := by
  sorry

end Arxiv.«2303.02832»
