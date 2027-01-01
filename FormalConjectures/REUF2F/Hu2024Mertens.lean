/-
Copyright 2027 The Formal Conjectures Authors.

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
# On a Mertens-type conjecture for number fields

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Daniel Hu, Ikuya Kaneko, Spencer Martin, and Carl Schildkraut.
Origin: [University of Virginia REU 2021](https://uva.theopenscholar.com/ken-ono/reus-archive-2021).
Reference: D. Hu, I. Kaneko, S. Martin, and C. Schildkraut, *On a Mertens-type conjecture for
number fields*, Math. Proc. Cambridge Philos. Soc. **177** (2024), 481–523;
doi:10.1017/S0305004124000306.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Hu2024Mertens
open scoped NumberField

open scoped Classical in
/-- The Mertens function of `K`, with half weight at norm exactly `x` (Section 1, p. 482). -/
def mertens (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  ∑ I ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).toFinset.erase ⊥,
    if (Ideal.absNorm I : ℝ) = x then (UniqueFactorizationMonoid.moebius I : ℝ) / 2
    else (UniqueFactorizationMonoid.moebius I : ℝ)

/-- **Conjecture 6.1** (p. 517). Infinitely many number fields, up to isomorphism, have only
finitely many Mertens sign changes.

Since the half-weighted function is constant between consecutive integers, finitely many sign
changes means eventual nonnegativity or nonpositivity, allowing zeros. No dicyclic or analytic
hypothesis is imposed. -/
@[category research open, AMS 11]
theorem conjecture_6_1 :
    ∃ (K : ℕ → Type) (fields : ∀ n, Field (K n)),
      letI := fields
      ∃ (numberFields : ∀ n, NumberField (K n)),
        letI := numberFields
        (∀ i j, i ≠ j → IsEmpty (K i ≃+* K j)) ∧
        ∀ n, ∃ X ≥ (1 : ℝ),
          ((∀ x ≥ X, 0 ≤ mertens (K n) x) ∨
           (∀ x ≥ X, mertens (K n) x ≤ 0)) := by
  sorry

end REUF2F.Hu2024Mertens
