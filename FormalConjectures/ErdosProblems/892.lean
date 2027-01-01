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
# Erdős Problem 892

*References:*
- [erdosproblems.com/892](https://www.erdosproblems.com/892)
- [ESS70] Erdős, P. and Sárközi, A. and Szemerédi, E., *On divisibility properties of sequences
  of integers*. Number Theory (Colloq., János Bolyai Math. Soc., Debrecen, 1968), North-Holland,
  Amsterdam (1970), 35–49. [PDF](https://www.renyi.hu/~p_erdos/1970-09.pdf)
- [Er80] Erdős, P., *A survey of problems in combinatorial number theory*. Ann. Discrete Math. 6
  (1980), 89–115, p. 101. [PDF](https://www.renyi.hu/~p_erdos/1980-03.pdf)
- [Er35] Erdős, P., *Note on sequences of integers no one of which is divisible by any other*.
  J. London Math. Soc. 10 (1935), 126–128. [PDF](https://www.renyi.hu/~p_erdos/1935-04.pdf)
- [ESS67] Erdős, P. and Sárközy, A. and Szemerédi, E., *On a theorem of Behrend*. J. Austral.
  Math. Soc. 7 (1967), 9–16. [PDF](https://www.renyi.hu/~p_erdos/1967-09.pdf)
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos892

/-- A sequence $a_0 < a_1 < \cdots$ of positive integers is primitive if no term divides
another. -/
def IsPrimitiveSeq (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (∀ n, 0 < a n) ∧ ∀ i j, i ≠ j → ¬ a i ∣ a j

/-- There is a primitive sequence $(a_n)$ and a constant $c$ with $a_n < c b_n$ for every $n$. -/
def HasPrimitiveBelow (b : ℕ → ℕ) : Prop :=
  ∃ a, IsPrimitiveSeq a ∧ ∃ c : ℕ, ∀ n, a n < c * b n

/-- The equation $(b_i, b_j) = b_r$ has no solution. Following [ESS70, p. 41], a solution must
have $b_i \nmid b_j$ and $b_j \nmid b_i$. -/
def NoGcdSolution (b : ℕ → ℕ) : Prop :=
  ∀ i j r, ¬ b i ∣ b j → ¬ b j ∣ b i → Nat.gcd (b i) (b j) ≠ b r

def erdos_892.parts.i.answer : (ℕ → ℕ) → Prop := sorry

/--
Let $b_1 < b_2 < \cdots$ be an infinite sequence of integers. What is the necessary and
sufficient condition that there should exist a primitive sequence $a_1 < \cdots$ satisfying
$a_n < c b_n$ for every $n$? [ESS70, p. 37], [Er80, p. 101]

The authors add that the conditions of `erdos_892.variants.summable` and
`erdos_892.variants.sum_lt` are necessary but not sufficient, and that "it is not clear if a
simple necessary and sufficient condition exists" [ESS70, p. 38].
-/
@[category research open, question value, AMS 11]
theorem erdos_892.parts.i :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) →
      (HasPrimitiveBelow b ↔ erdos_892.parts.i.answer b) := by
  sorry

/--
Let $b_1 < b_2 < \cdots$ be a sequence for which $(b_i, b_j) = b_r$ is not solvable. Does there
then exist a primitive sequence $a_1 < \cdots$ satisfying $a_k < c b_k$ for $k = 1, 2, \ldots$?
[ESS70, p. 42]

Here a solution of $(b_i, b_j) = b_r$ must have $b_i \nmid b_j$ and $b_j \nmid b_i$
[ESS70, p. 41].
-/
@[category research open, question, AMS 11]
theorem erdos_892.parts.ii :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoGcdSolution b → HasPrimitiveBelow b := by
  sorry

def erdos_892.parts.iii.answer : (ℕ → ℕ) → Prop := sorry

/--
Let $n_1 < n_2 < \cdots$. What is the necessary and sufficient condition that there should exist
a primitive sequence $A = \{a_k\}$ satisfying $A(2^{n_i}) > c 2^{n_i}$ for every $i$ and an
absolute constant $c > 0$? [Er80, p. 101]

Here $A(x)$ counts the $a_k \in [1, x]$, as on erdosproblems.com.
-/
@[category research open, question value, AMS 11]
theorem erdos_892.parts.iii :
    ∀ n : ℕ → ℕ, StrictMono n →
      ((∃ A : Set ℕ, 0 ∉ A ∧ IsAntichain (· ∣ ·) A ∧ ∃ c > (0 : ℝ),
        ∀ i, c * 2 ^ n i < ((A ∩ Set.Icc 1 (2 ^ n i)).ncard : ℝ)) ↔
        erdos_892.parts.iii.answer n) := by
  sorry

/--
If a primitive sequence $a_n < c b_n$ exists, then
$$\sum_{i} \frac{1}{b_i \log b_i} < \infty.$$
This is the first half of [ESS70, p. 37, (6)]. It follows from the theorem of [Er35] that
$\sum_n \frac{1}{a_n \log a_n}$ converges for every primitive sequence.
-/
@[category research solved, AMS 11]
theorem erdos_892.variants.summable (b : ℕ → ℕ) (hb : StrictMono b) (hb₀ : ∀ n, 0 < b n)
    (h : HasPrimitiveBelow b) :
    Summable fun i ↦ 1 / ((b i : ℝ) * Real.log (b i)) := by
  sorry

/--
If a primitive sequence $a_n < c b_n$ exists, then
$$\sum_{b_i < x} \frac{1}{b_i} = o\left(\frac{\log x}{(\log \log x)^{1/2}}\right).$$
This is the second half of [ESS70, p. 37, (6)]. It follows from [ESS67, Theorem 1], which proves
the same bound for every infinite primitive sequence. The sum runs over `i < x`, which contains
every `i` with `b i < x` since `b` is strictly increasing.
-/
@[category research solved, AMS 11]
theorem erdos_892.variants.sum_lt (b : ℕ → ℕ) (hb : StrictMono b) (hb₀ : ∀ n, 0 < b n)
    (h : HasPrimitiveBelow b) :
    (fun x : ℕ ↦ ∑ i ∈ (Finset.range x).filter (b · < x), (1 : ℝ) / b i) =o[atTop]
      fun x : ℕ ↦ Real.log x / Real.sqrt (Real.log (Real.log x)) := by
  sorry

/-- A primitive sequence satisfies `NoGcdSolution`, so `erdos_892.parts.ii` contains the
case where $(b_n)$ is itself primitive. -/
@[category test, AMS 11]
theorem IsPrimitiveSeq.noGcdSolution {b : ℕ → ℕ} (hb : IsPrimitiveSeq b) :
    NoGcdSolution b := by
  intro i j r hij _ h
  have hri : b r ∣ b i := h ▸ Nat.gcd_dvd_left _ _
  by_cases hr : r = i
  · subst hr
    exact hij (h ▸ Nat.gcd_dvd_right _ _)
  · exact hb.2.2 r i hr hri

/-- The integers $2, 3, 4, \ldots$ do not satisfy `NoGcdSolution`: $(4, 6) = 2$. -/
@[category test, AMS 11]
theorem not_noGcdSolution_add_two : ¬ NoGcdSolution (· + 2) := by
  intro h
  exact h 2 4 0 (by decide) (by decide) (by decide)

/-- The powers of two satisfy `NoGcdSolution`, since any two of them are comparable under
divisibility. They are not primitive, so `NoGcdSolution` is weaker than primitivity. -/
@[category test, AMS 11]
theorem noGcdSolution_two_pow : NoGcdSolution (2 ^ ·) := by
  intro i j _ hij hji _
  rcases le_total i j with h | h
  · exact hij (Nat.pow_dvd_pow 2 h)
  · exact hji (Nat.pow_dvd_pow 2 h)

end Erdos892
