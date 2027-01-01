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
# A relation on (omega, <) of intermediate degree spectrum on a cone

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Jad Damaj and Matthew Harrison-Trainor.
Origin: [University of Michigan REU
2023](https://lsa.umich.edu/content/dam/math-assets/reu-su22/reu-2023/Damaj%2CJad_REU_Report_2023.pdf).
Reference: J. Damaj and M. Harrison-Trainor, *A relation on (omega, <) of intermediate degree
spectrum on a cone*, J. Symbolic Logic (2025), 1--39; doi:10.1017/jsl.2025.10164.
-/

@[expose] public section

namespace REUF2F.Damaj2025Relation
/-- Every point lies in a finite interval closed under the function and under all inverse images
(Definition 2.6). The function need not be injective. -/
def IsBlockFunction (f : ℕ → ℕ) : Prop :=
  ∀ n, ∃ a b : ℕ,
    n ∈ Set.Icc a b ∧ ∀ x, (f x ∈ Set.Icc a b ↔ x ∈ Set.Icc a b)

/-- The degree spectrum on `(ω, <)`: the degrees of transported functions joined with `X`
(Definition 2.3). -/
def relativeDegreeSpectrum (f : ℕ → ℕ) (X : ℕ → Bool) : Set TuringDegree :=
  fun d ↦ ∃ e : Equiv.Perm ℕ,
    ComputableIn {fun n ↦ Part.some (X n).toNat}
        (fun p : ℕ × ℕ ↦ decide (e.symm p.1 < e.symm p.2)) ∧
      d = toAntisymmetrization TuringReducible
        (fun n ↦ Part.some
          (if n % 2 = 0 then e (f (e.symm (n / 2))) else (X (n / 2)).toNat))

/-- **Conjecture 4.16**. Two block functions have incomparable degree spectra on a cone.

Containment on a cone is interpreted as eventual inclusion, as in Definition 2.4. -/
@[category research open, AMS 3]
theorem conjecture_4_16 :
    ∃ f g : ℕ → ℕ,
      IsBlockFunction f ∧ IsBlockFunction g ∧
        (¬∃ X : ℕ → Bool,
          ∀ Y : ℕ → Bool,
            TuringReducible (fun n ↦ Part.some (X n).toNat)
              (fun n ↦ Part.some (Y n).toNat) →
            relativeDegreeSpectrum f Y ⊆ relativeDegreeSpectrum g Y) ∧
        ¬∃ X : ℕ → Bool,
          ∀ Y : ℕ → Bool,
            TuringReducible (fun n ↦ Part.some (X n).toNat)
              (fun n ↦ Part.some (Y n).toNat) →
            relativeDegreeSpectrum g Y ⊆ relativeDegreeSpectrum f Y := by
  sorry

end REUF2F.Damaj2025Relation
