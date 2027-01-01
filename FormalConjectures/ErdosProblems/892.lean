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
- [ESS67] Erdős, P., Sárközy, A., and Szemerédi, E., *On a theorem of Behrend*. J. Austral. Math.
  Soc. (1967), 9--16.
- [ESS70] Erdős, P., Sárközy, A., and Szemerédi, E., *On divisibility properties of sequences of
  integers*. Number Theory (Colloq., János Bolyai Math. Soc., Debrecen, 1968), North-Holland,
  Amsterdam (1970), 35--49.
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89--115.
- [Er98] Erdős, Paul, *Some of my new and almost new problems and results in combinatorial number
  theory*. Number theory (Eger, 1996) (1998), 169--180.
-/

@[expose] public section

namespace Erdos892

/-- A sequence $a_0 < a_1 < \cdots$ of positive integers is primitive if no term divides
another. -/
def IsPrimitiveSeq (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (∀ n, 0 < a n) ∧ ∀ i j, i ≠ j → ¬ a i ∣ a j

/-- There exist a primitive sequence $(a_n)$ and a constant $c$ with $a_n < c b_n$ for every $n$. -/
def HasPrimitiveBelow (b : ℕ → ℕ) : Prop :=
  ∃ a, IsPrimitiveSeq a ∧ ∃ c : ℕ, ∀ n, a n < c * b n

/-- The equation $\gcd(b_i, b_j) = b_r$ has no nontrivial solution, that is, no solution with
$b_i \nmid b_j$ and $b_j \nmid b_i$ [ESS70, p. 41]. For strictly increasing $b$, this is equivalent
to requiring $i, j, r$ pairwise distinct. -/
def NoGcdSolution (b : ℕ → ℕ) : Prop :=
  ∀ i j r, ¬ b i ∣ b j → ¬ b j ∣ b i → Nat.gcd (b i) (b j) ≠ b r

set_option linter.style.formal_proof_palomar false in
/--
Is it true that for every strictly increasing sequence $b_0 < b_1 < \cdots$ of positive integers
with no nontrivial solution to $\gcd(b_i, b_j) = b_r$, there exists a primitive sequence
$a_0 < a_1 < \cdots$ (no term divides another) satisfying $a_n \ll b_n$ for all $n$
[ESS70, p. 42; Er80, p. 101]?

The answer is yes, with the universal bound $a_n \le 16384 \, b_n$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/shubhamphal/erdos-892/blob/60f362be1754a361c2bca8d6663a366afc58a92b/Erdos892.lean#L2842"]
theorem erdos_892.parts.ii :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoGcdSolution b → HasPrimitiveBelow b := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Strengthened uniform form of `erdos_892.parts.ii`: every strictly increasing sequence of positive
integers $b$ satisfying `NoGcdSolution b` admits a primitive sequence $a$ with
$1 < a_n \le 16384 \, b_n$ for all $n$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/shubhamphal/erdos-892/blob/60f362be1754a361c2bca8d6663a366afc58a92b/Erdos892.lean#L2778"]
theorem erdos_892.variants.uniform_constant :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoGcdSolution b →
      ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ (∀ n, 1 < a n) ∧ ∀ n, a n ≤ 16384 * b n := by
  sorry

end Erdos892
