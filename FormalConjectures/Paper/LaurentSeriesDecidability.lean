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
# Decidability of the first-order theory of $\mathbb{F}_p((t))$

For a prime $p$, let $\mathbb{F}_p((t))$ be the field of formal Laurent series over the finite
field $\mathbb{F}_p$. The open question is whether the set of first-order sentences true in
$\mathbb{F}_p((t))$, in the language of rings, is decidable.

Ax–Kochen and Ershov proved decidability of the theory of $\mathbb{Q}_p$. The analogous question
for $\mathbb{F}_p((t))$ remains open. Anscombe and Fehm proved that the existential theory is
decidable. Later work decides some further fragments, including the $\exists_3$-theory with a
parameter for $t$. A December 2025 survey still lists a complete axiomatization and the
decidability of $\mathbb{F}_p((t))$ as an open problem.

The field $\mathbb{F}_p((t))$ is encoded by Mathlib's Laurent series `LaurentSeries (ZMod p)`.
The language of rings is `FirstOrder.Language.ring`. Decidability of a theory is
`FirstOrder.Language.Theory.IsDecidable`.

*References:*
- [AK65] J. Ax and S. Kochen, *Diophantine problems over local fields I, II*, Amer. J. Math.
  **87** (1965), 605–648.
- [AF16] S. Anscombe and A. Fehm, *The existential theory of equicharacteristic henselian valued
  fields*, Algebra Number Theory **10** (2016), 665–683.
- [Kuh01] F.-V. Kuhlmann, *Elementary properties of power series fields over finite fields*,
  J. Symbolic Logic **66** (2001), 771–791.
- [Kuh25] F.-V. Kuhlmann, *Model theory of tame valued fields and beyond: recent developments and
  open questions*, 2025. arXiv:2512.06386, §9, Open Problem 8.
- [AF26] S. Anscombe and A. Fehm, *Existential fragments of theories of henselian valued fields*,
  2026. arXiv:2601.17395.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring

namespace LaurentSeriesDecidability

/-- The field $\mathbb{F}_p((t))$, encoded as Mathlib Laurent series over `ZMod p`. -/
abbrev LaurentSeriesFp (p : ℕ) :=
  LaurentSeries (ZMod p)

/-- The ring-language structure on $\mathbb{F}_p((t))$ induced by its field operations. -/
@[instance_reducible]
noncomputable def laurentRingStructure (p : ℕ) : Language.ring.Structure (LaurentSeriesFp p) :=
  (compatibleRingOfRing (LaurentSeriesFp p)).toStructure

/-- The first-order theory of $\mathbb{F}_p((t))$ in the language of rings. -/
noncomputable def firstOrderTheory (p : ℕ) [Fact p.Prime] : Language.ring.Theory :=
  @Language.completeTheory Language.ring (LaurentSeriesFp p) (laurentRingStructure p)

/-- The sentence $1 = 1$. -/
def oneEqOne : Language.ring.Sentence :=
  (1 : Language.ring.Term Empty).equal 1

/-- The sentence $0 \ne 1$. -/
def zeroNeOne : Language.ring.Sentence :=
  ((0 : Language.ring.Term Empty).equal 1).not

/-- $\mathbb{F}_p((t))$ is a field. -/
@[category test, AMS 3 11]
theorem laurentSeriesFp_field (p : ℕ) [Fact p.Prime] : Nonempty (Field (LaurentSeriesFp p)) :=
  ⟨inferInstance⟩

/-- The constant series $p$ vanishes in $\mathbb{F}_p((t))$. -/
@[category test, AMS 3 11]
theorem laurentSeriesFp_natCast_p (p : ℕ) [Fact p.Prime] :
    (p : LaurentSeriesFp p) = 0 := by
  rw [← map_natCast (HahnSeries.C : ZMod p →+* LaurentSeriesFp p) p]
  simp

/-- The sentence $1 = 1$ holds in $\mathbb{F}_p((t))$. -/
@[category test, AMS 3 11]
theorem realize_oneEqOne (p : ℕ) [Fact p.Prime] :
    @Sentence.Realize Language.ring (LaurentSeriesFp p) (laurentRingStructure p) oneEqOne := by
  let := laurentRingStructure p
  let := compatibleRingOfRing (LaurentSeriesFp p)
  simp [oneEqOne, Sentence.Realize]

/-- The sentence $0 \ne 1$ holds in $\mathbb{F}_p((t))$. -/
@[category test, AMS 3 11]
theorem realize_zeroNeOne (p : ℕ) [Fact p.Prime] :
    @Sentence.Realize Language.ring (LaurentSeriesFp p) (laurentRingStructure p) zeroNeOne := by
  let := laurentRingStructure p
  let := compatibleRingOfRing (LaurentSeriesFp p)
  simp [zeroNeOne, Sentence.Realize, Formula.realize_not]

/-- For every sentence, the sentence or its negation belongs to the theory of
$\mathbb{F}_p((t))$. -/
@[category test, AMS 3 11]
theorem mem_or_not_mem_firstOrderTheory (p : ℕ) [Fact p.Prime]
    (φ : Language.ring.Sentence) :
    φ ∈ firstOrderTheory p ∨ φ.not ∈ firstOrderTheory p :=
  @completeTheory.mem_or_not_mem Language.ring (LaurentSeriesFp p) (laurentRingStructure p) φ

/--
Is the first-order theory of $\mathbb{F}_p((t))$ in the language of rings decidable for every
prime $p$?
-/
@[category research open, question, AMS 3 11]
theorem laurent_series_decidability :
    ∀ p : ℕ, ∀ _ : Fact p.Prime, (firstOrderTheory p).IsDecidable := by
  sorry

end LaurentSeriesDecidability
