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
# Erdős Problem 432

*References:*
- [erdosproblems.com/432](https://www.erdosproblems.com/432)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial
  number theory*. Monographies de L'Enseignement Mathematique (1980), p. 85.
-/

@[expose] public section

namespace Erdos432

open Filter
open scoped Pointwise

/-- The number of distinct elements of $A+B$ in $\{1,\ldots,n\}$. -/
noncomputable def sumsetCounting (A B : Set ℕ) (n : ℕ) : ℕ :=
  ((A + B) ∩ Set.Icc 1 n).ncard

/-- The counting function is zero at zero. -/
@[category test, AMS 11]
theorem sumsetCounting_zero (A B : Set ℕ) : sumsetCounting A B 0 = 0 := by
  simp [sumsetCounting]

/-- An empty summand gives an empty sumset. -/
@[category test, AMS 11]
theorem sumsetCounting_empty_left (B : Set ℕ) (n : ℕ) :
    sumsetCounting ∅ B n = 0 := by
  simp [sumsetCounting]

def erdos_432.answer : Set (ℕ → ℝ) := by sorry

/--
Let $A,B\subseteq \mathbb{N}$ be two infinite sets. How dense can $A+B$ be if all elements
of $A+B$ are pairwise relatively prime?

Asked by Straus, inspired by a problem of Ostmann (see Problem 431).

Here density is measured by the counting function $|(A+B)\cap\{1,\ldots,n\}|$.
The answer specifies the attainable asymptotic orders, up to positive constant factors,
represented by eventually nonnegative functions $f\colon\mathbb{N}\to\mathbb{R}$.
-/
@[category research open, AMS 11, question value]
theorem erdos_432 :
    (erdos_432.answer : Set (ℕ → ℝ)) =
      {f | (∀ᶠ n in atTop, 0 ≤ f n) ∧
        ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (A + B).Pairwise Nat.Coprime ∧
          (fun n ↦ (sumsetCounting A B n : ℝ)) =Θ[atTop] f} := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Partial result for finite sets: if the distinct elements of $A+B$ are pairwise coprime, then for
every $d > 1$ at most $d$ ordered pairs $(a, b) \in A \times B$ satisfy $d \mid a + b$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/nulltakt/papers/blob/13956b84bc48764f120dd39446f49937e7371d37/erdos-432/CoprimeSumsets.lean#L15"]
theorem erdos_432.variants.divisible_pairs_card_le (A B : Finset ℕ) {d : ℕ} (hd : 1 < d)
    (hcop : ∀ s ∈ A + B, ∀ t ∈ A + B, s ≠ t → s.Coprime t) :
    ((A ×ˢ B).filter fun ab => d ∣ ab.1 + ab.2).card ≤ d := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Partial result for finite sets: if the distinct elements of $A+B$ are pairwise coprime and the
elements of $A$ and $B$ are positive, then the ordered pairs with composite sum at most $Y$ number
at most the sum of the primes up to $\sqrt{Y}$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/nulltakt/papers/blob/13956b84bc48764f120dd39446f49937e7371d37/erdos-432/CoprimeSumsets.lean#L41"]
theorem erdos_432.variants.composite_pairs_card_le (A B : Finset ℕ) {Y : ℕ}
    (hposA : ∀ a ∈ A, 0 < a) (hposB : ∀ b ∈ B, 0 < b)
    (hcop : ∀ s ∈ A + B, ∀ t ∈ A + B, s ≠ t → s.Coprime t) :
    ((A ×ˢ B).filter fun ab => ab.1 + ab.2 ≤ Y ∧ ¬ (ab.1 + ab.2).Prime).card ≤
      ∑ p ∈ (Finset.range (Y.sqrt + 1)).filter Nat.Prime, p := by
  sorry

end Erdos432
