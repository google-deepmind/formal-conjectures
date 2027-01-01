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
# Erdős Problem 13

*Reference:* [erdosproblems.com/13](https://www.erdosproblems.com/13)
-/

@[expose] public section

open Finset Nat

namespace Erdos13

/--
A finite set of naturals `A` is said to be forbidden-triple-free if for all `a, b, c ∈ A`,
if `a < min(b, c)` then `a` does not divide `b + c`.
-/
def IsForbiddenTripleFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < min b c → ¬ (a ∣ b + c)

set_option linter.style.formal_proof_palomar false in
/--
If $A \subseteq \{1, ..., N\}$ is a set with no $a, b, c \in A$ such that $a | (b+c)$ and
$a < \min(b,c)$, then $|A| \le N/3 + O(1)$. This has been solved by Bedert [Be23].

[Be23] Bedert, B., _On a problem of Erdős and Sárközy about sequences with no term dividing
the sum of two larger terms_. arXiv:2301.07065 (2023).
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos13.lean#L8261"]
theorem erdos_13 : ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N, IsForbiddenTripleFree A →
    (A.card : ℝ) ≤ (N : ℝ) / 3 + C := by
  sorry

/--
A general version asks, for a fixed $r \in \mathbb{N}$, if a set
$A \subseteq \{1, ..., N\}$ has no $a \in A$ and $b_1, ..., b_r \in A$ such that
$a | (b_1 + ... + b_r)$ and $a < \min(b_1, ..., b_r)$, then is it true that
$|A| \le N/(r+1) + O(1)$?
-/
@[category research open, question, AMS 5 11]
theorem erdos_13.variants.general : ∀ r : ℕ, ∃ C : ℝ, ∀ N : ℕ,
    ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C := by
  sorry

/--
The case $r = 1$ of `erdos_13.variants.general` is classical. If no $a \in A$ divides a larger
$b \in A$, then distinct elements of $A$ have distinct odd parts, so
$|A| \le \lceil N/2 \rceil \le N/2 + 1$.
-/
@[category textbook, AMS 5 11]
theorem erdos_13.variants.general_one : ∃ C : ℝ, ∀ N : ℕ,
    ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin 1 → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / 2 + C := by
  refine ⟨1, fun N A hA h => ?_⟩
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => (mem_Icc.1 (hA ha)).1
  -- Distinct elements of `A` have distinct odd parts.
  have hinj : Set.InjOn (fun n => ordCompl[2] n) A := by
    intro a ha b hb hab
    simp only at hab
    have key : ∀ x ∈ A, ∀ y ∈ A, ordCompl[2] x = ordCompl[2] y →
        x.factorization 2 ≤ y.factorization 2 → x ∣ y := by
      intro x hx y hy hxy hle
      rw [← Nat.ordProj_mul_ordCompl_eq_self x 2, ← Nat.ordProj_mul_ordCompl_eq_self y 2, hxy]
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hle) _
    by_contra hne
    rcases le_total (a.factorization 2) (b.factorization 2) with hle | hle
    · have hd := key a ha b hb hab hle
      exact h a ha (fun _ => b) (fun _ => hb)
        (fun _ => lt_of_le_of_ne (Nat.le_of_dvd (hpos b hb) hd) hne) (by simpa using hd)
    · have hd := key b hb a ha hab.symm hle
      exact h b hb (fun _ => a) (fun _ => ha)
        (fun _ => lt_of_le_of_ne (Nat.le_of_dvd (hpos a ha) hd) (Ne.symm hne)) (by simpa using hd)
  -- Odd parts are odd numbers in `[1, N]`, and there are `(N + 1) / 2` of those.
  have hsub : A.image (fun n => ordCompl[2] n) ⊆
      (range ((N + 1) / 2)).image (fun k => 2 * k + 1) := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hm
    have hodd : Odd (ordCompl[2] a) := by
      rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
      exact Nat.not_dvd_ordCompl Nat.prime_two (hpos a ha).ne'
    have hle : ordCompl[2] a ≤ N :=
      (Nat.ordCompl_le a 2).trans (mem_Icc.1 (hA ha)).2
    obtain ⟨k, hk⟩ := hodd
    exact mem_image.2 ⟨k, mem_range.2 (by omega), hk.symm⟩
  have hcard : A.card ≤ (N + 1) / 2 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)
  have : ((N + 1) / 2 : ℕ) ≤ ((N : ℝ) + 1) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (N + 1) 2
  linarith [(Nat.cast_le (α := ℝ)).2 hcard]

end Erdos13
