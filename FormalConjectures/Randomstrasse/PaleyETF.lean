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
# Restricted conditioning of the Paley equiangular tight frame

Conjecture 29 of Randomstrasse 101, in its bounded-condition-number formulation.

*References:*
- [Randomstrasse 101, Problems 25–29](https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/).
- [Bandeira et al., *Randomstrasse 101: Open Problems of 2025*](https://arxiv.org/abs/2603.29571).
- [Satake, *On the Paley RIP and Paley graph extractor*, Definition 11](https://arxiv.org/abs/2405.08608).
-/

@[expose] public section

namespace PaleyETF

/-- Rows of the Paley frame: the squares in the prime field, including zero. -/
noncomputable def rows (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter IsSquare

/-- Entries on the frame rows. The column indexed by `none` is the coordinate
vector at row zero; all other columns are scaled Fourier columns. -/
noncomputable def entry {p : ℕ} [Fact p.Prime] (r : ZMod p) : Option (ZMod p) → ℂ
  | none => if r = 0 then 1 else 0
  | some j => if r = 0 then (1 / Real.sqrt p : ℝ)
      else (Real.sqrt (2 / (p : ℝ)) : ℂ) * ZMod.stdAddChar (r * j)

/-- Squared Euclidean norm of the linear combination of the selected columns. -/
noncomputable def energy {p : ℕ} [Fact p.Prime]
    (S : Finset (Option (ZMod p))) (x : S → ℂ) : ℝ :=
  ∑ r ∈ rows p, Complex.normSq (∑ j : S, entry r j.val * x j)

/-- **Randomstrasse 101, Conjecture 29.** All nonempty submatrices of the Paley
frame with at most $p^{1/2+\varepsilon}$ distinct columns have condition number at
most a universal $K$, for sufficiently large primes $p\equiv 1\pmod 4$.
Here $a$ may depend on the selected columns and bounds their least squared singular
value from below. The upper bound uses $K^2$ because the energies are squared. -/
@[category research open, AMS 15 42]
theorem paley_etf :
    ∃ (ε K : ℝ) (p₀ : ℕ), 0 < ε ∧ ε < 1 / 2 ∧ 1 ≤ K ∧
      ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → p % 4 = 1 →
        ∀ S : Finset (Option (ZMod p)), S.Nonempty → (S.card : ℝ) ≤ (p : ℝ) ^ (1 / 2 + ε) →
          ∃ a : ℝ, 0 < a ∧ ∀ x : S → ℂ,
            a * (∑ j, Complex.normSq (x j)) ≤ energy S x ∧
              energy S x ≤ K ^ 2 * a * (∑ j, Complex.normSq (x j)) := by
  sorry

/-- The zero-frequency Fourier row is scaled by one over the square root of the prime. -/
@[category test, AMS 15]
theorem paley_etf.test.fourier_zero_row {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    entry (0 : ZMod p) (some j) = ((1 / Real.sqrt p : ℝ) : ℂ) := by
  simp [entry]

/-- The distinguished column has Euclidean norm one on the actual row set. -/
@[category test, AMS 15]
theorem paley_etf.test.extra_column_norm {p : ℕ} [Fact p.Prime] :
    ∑ r ∈ rows p, Complex.normSq (entry r none) = 1 := by
  classical
  simp [entry, apply_ite, rows]

/-- The extra column has value one at the zero frequency and vanishes elsewhere. -/
@[category test, AMS 15]
theorem paley_etf.test.extra_column {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    entry r none = if r = 0 then 1 else 0 := rfl

/-- The zero frequency is included among the frame rows. -/
@[category test, AMS 15]
theorem paley_etf.test.zero_frequency {p : ℕ} [Fact p.Prime] :
    (0 : ZMod p) ∈ rows p := by
  classical
  simp [rows]

end PaleyETF
