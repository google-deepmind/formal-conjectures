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
# Representation functions with prescribed rates of growth

Fix $h \ge 2$ and positive integers $b_1, \dots, b_h$ with $\gcd(b_1, \dots, b_h) = 1$. For
$A \subseteq \mathbb{Z}_{\ge 0}$ let $r_{A,h}(n)$ be the number of solutions
$(k_1, \dots, k_h) \in A^h$ of $b_1 k_1 + \dots + b_h k_h = n$. The weighted statement below
allows distinct coefficients. Its counterexample does not apply to the classical Erdős–Turán
conjecture, where all coefficients are one.

*Reference:*
[Representation functions with prescribed rates of growth](https://arxiv.org/abs/2405.01530)

**Representation functions with prescribed rates of growth**
by *Christian Táfula*
-/

@[expose] public section

open Filter

namespace Arxiv.«2405.01530»

/-- `repCount b A n` is the number of solutions `(k₁, …, k_h) ∈ Aʰ` of
`b₁ k₁ + ⋯ + b_h k_h = n`. -/
noncomputable def repCount {h : ℕ} (b : Fin h → ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  {k : Fin h → ℕ | (∀ i, k i ∈ A) ∧ ∑ i, b i * k i = n}.ncard

/-- Nonnegative integers with base-four digits in `{0, 1}`. -/
private inductive Moser : ℕ → Prop
  | zero : Moser 0
  | step {n r : ℕ} : Moser n → r < 2 → Moser (4 * n + r)

/-- **Conjecture 1.6** fails for the unrestricted weights in this formulation.
For $(1,2)$, each base-four digit splits uniquely as $u + 2v$ with $u,v \in \{0,1\}$.
Thus Moser's set gives exactly one representation of every $n$, violating the proposed
lower bound for $c = 1/2$.

See [L. Moser, *An application of generating series*, Eq. (5)](https://oeis.org/A000695/a000695.pdf)
and [Kiss and Sándor, p. 2](https://arxiv.org/abs/2303.09878). -/
@[category research solved, AMS 11]
theorem limsup_repCount_ge_one :
    ¬ ∀ (h : ℕ), 2 ≤ h → ∀ (b : Fin h → ℕ), (∀ i, 0 < b i) →
      Finset.univ.gcd b = 1 → ∀ (A : Set ℕ), (∀ᶠ n in atTop, 0 < repCount b A n) →
      ∀ c : ℝ, c < 1 → ∃ᶠ n : ℕ in atTop, c * Real.log n < (repCount b A n : ℝ) := by
  intro H
  let b : Fin 2 → ℕ := ![1, 2]
  have peel {x : ℕ} (hx : Moser x) : Moser (x / 4) ∧ x % 4 < 2 := by
    cases hx with
    | zero => exact ⟨Moser.zero, by decide⟩
    | @step n r hn hr => exact ⟨by rwa [show (4 * n + r) / 4 = n by omega], by omega⟩
  have splitDigits (n : ℕ) : ∃ x y : ℕ, Moser x ∧ Moser y ∧ x + 2 * y = n ∧
      ∀ a d : ℕ, Moser a → Moser d → a + 2 * d = n → a = x ∧ d = y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · exact ⟨0, 0, Moser.zero, Moser.zero, by omega, by intros; omega⟩
      obtain ⟨x, y, hx, hy, he, hu⟩ := ih (n / 4) (by omega)
      refine ⟨4 * x + n % 2, 4 * y + n % 4 / 2, Moser.step hx (by omega),
        Moser.step hy (by omega), by omega, ?_⟩
      intro a d ha hd had
      obtain ⟨ha', ra⟩ := peel ha
      obtain ⟨hd', rd⟩ := peel hd
      obtain ⟨ax, dy⟩ := hu (a / 4) (d / 4) ha' hd' (by omega)
      omega
  have count (n : ℕ) : repCount b {x | Moser x} n = 1 := by
    obtain ⟨x, y, hx, hy, he, hu⟩ := splitDigits n
    refine Set.ncard_eq_one.mpr ⟨![x, y], ?_⟩
    ext k
    change ((∀ i, Moser (k i)) ∧ ∑ i, b i * k i = n) ↔ k = ![x, y]
    rw [Fin.sum_univ_two]
    change ((∀ i, Moser (k i)) ∧ 1 * k 0 + 2 * k 1 = n) ↔ _
    rw [one_mul]
    constructor
    · rintro ⟨hk, h⟩
      obtain ⟨h₀, h₁⟩ := hu (k 0) (k 1) (hk 0) (hk 1) h
      funext i
      fin_cases i <;> first | exact h₀ | exact h₁
    · rintro rfl
      exact ⟨by intro i; fin_cases i; exact hx; exact hy, he⟩
  have hg : Finset.univ.gcd b = 1 :=
    Nat.eq_one_of_dvd_one (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2)) (f := b))
  have hp : ∀ᶠ n in atTop, 0 < repCount b {x | Moser x} n :=
    Eventually.of_forall fun n => by rw [count]; decide
  have hf := H 2 le_rfl b (by intro i; fin_cases i <;> decide) hg _ hp (1 / 2) (by norm_num)
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hl⟩ := (hf.and_eventually (ht.eventually (eventually_ge_atTop 2))).exists
  rw [count, Nat.cast_one] at hn
  change 2 ≤ Real.log n at hl
  linarith

end Arxiv.«2405.01530»
