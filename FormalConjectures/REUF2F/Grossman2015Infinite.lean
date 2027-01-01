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
# An Infinite Family of Non-Abelian Monogenic Number Fields

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Ofer Grossman and Dongkwan Kim.
Origin: [MIT SPUR 2015](https://math.mit.edu/research/undergraduate/spur/past-projects.html).
Reference: O. Grossman and D. Kim, *An Infinite Family of Non-Abelian Monogenic Number Fields*,
MIT research report, November 11, 2015, 8 pp.,
https://math.mit.edu/documents/spur/2015grossman-kim.pdf.
-/

@[expose] public section

namespace REUF2F.Grossman2015Infinite
/-- **Unnumbered conjecture** (Section 4, first paragraph, p. 7). For every `n ≥ 3`, there are
infinitely many pairwise non-isomorphic Galois number fields with Galois group `Sₙ` whose ring of
integers has a power integral basis.

The bound `n ≥ 3` expands the source's non-abelian antecedent. Each field is itself Galois, not
merely a degree-`n` field with `Sₙ` normal closure, so its power basis has length `n!`. -/
@[category research open, AMS 11 12]
theorem symmetric_galois_monogenic_families (n : ℕ) (hn : 3 ≤ n) :
    ∃ (K : ℕ → Type) (fields : ∀ i, Field (K i)),
      letI := fields
      ∃ (numberFields : ∀ i, NumberField (K i)),
        letI := numberFields
        (∀ i j, i ≠ j → IsEmpty (K i ≃ₐ[ℚ] K j)) ∧
        ∀ i, IsGalois ℚ (K i) ∧
          Nonempty ((K i ≃ₐ[ℚ] K i) ≃* Equiv.Perm (Fin n)) ∧
          Nonempty (PowerBasis ℤ (NumberField.RingOfIntegers (K i))) := by
  sorry

end REUF2F.Grossman2015Infinite
