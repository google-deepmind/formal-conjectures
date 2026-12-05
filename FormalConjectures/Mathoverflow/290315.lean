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
# Mathoverflow 290315

Following P. Dodos (2004), a subset $A \subseteq \mathbb{R}$ is called *generically Haar-null* if
the set $T(A) = \{\mu \in P(\mathbb{R}) : \forall x \in \mathbb{R},\ \mu(A + x) = 0\}$ of its test
probability measures is comeager in the Polish space $P(\mathbb{R})$ of Borel probability measures
on $\mathbb{R}$ endowed with the weak topology. Taras Banakh (January 2018) posed two conjectures on Borel subsets of $\mathbb{R}$:

1. (**Conjecture 1**) There exists a Borel generically Haar-null set $A \subseteq \mathbb{R}$ that
   cannot be covered by countably many compact Haar-null (i.e., Lebesgue-null) sets.
2. (**Conjecture 2**) There exists a Borel meager Haar-null set $A \subseteq \mathbb{R}$ that is not
   generically Haar-null.

An analytic (and hence any Borel) subset $A \subseteq \mathbb{R}$ is in fact generically Haar-null
if and only if $A$ can be covered by countably many compact (equivalently, closed) Lebesgue-null
sets. Thus Conjecture 1 is **false** (and so is the conjunction of both conjectures), whereas
Conjecture 2 is **true** (witnessed by a dense $G_\delta$ Lebesgue-null subset of the Lebesgue
support of a fat Cantor set in $[0, 1]$). This also settles on $\mathbb{R}$ the corresponding open
problem of T. Banakh, Sz. Głąb, E. Jabłońska, and J. Swaczyna (*Dissertationes Math.* 564, 2021) by
establishing $\sigma\overline{\mathcal{N}} = \mathcal{GHN} \subsetneq \mathcal{N} \cap \mathcal{M}$,
and yields a complete classification of Dodos's trichotomy for Borel subsets of $\mathbb{R}$.

*Reference:* [mathoverflow/290315](https://mathoverflow.net/questions/290315) asked by
[*Taras Banakh*](https://mathoverflow.net/users/61536/taras-banakh)
-/

@[expose] public section

namespace Mathoverflow290315

open Filter MeasureTheory Set TopologicalSpace

/-- The set of test probability measures witnessing Haar-nullness of `A ⊆ ℝ`. -/
def testMeasures (A : Set ℝ) : Set (ProbabilityMeasure ℝ) :=
  {μ | ∀ x : ℝ, (μ : Measure ℝ) ((fun y => y + x) '' A) = 0}

/-- A subset `A ⊆ ℝ` is generically Haar-null if `testMeasures A` is comeager in
`ProbabilityMeasure ℝ`. -/
def GenHaarNull (A : Set ℝ) : Prop :=
  testMeasures A ∈ residual (ProbabilityMeasure ℝ)

/-- Membership in the `σ`-ideal `ℰ` of subsets of `ℝ` covered by countably many compact
Lebesgue-null sets. -/
def CoveredByCompactNull (A : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n

set_option linter.style.formal_proof_palomar false in
/--
Disproof of the conjunction of Conjectures 1 and 2 in
[mathoverflow/290315](https://mathoverflow.net/questions/290315), since Conjecture 1 fails.
-/
@[category research solved, AMS 3 28 54 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-290315/blob/8641b68d12220bd400f4ba5680ec2b196cc75009/Mathoverflow290315.lean#L2248"]
theorem mathoverflow_290315 :
    ¬ ((∃ A : Set ℝ, MeasurableSet A ∧ GenHaarNull A ∧
        ¬ ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n) ∧
      (∃ A : Set ℝ, MeasurableSet A ∧ IsMeagre A ∧ volume A = 0 ∧ ¬ GenHaarNull A)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Disproof of Conjecture 1 in [mathoverflow/290315](https://mathoverflow.net/questions/290315): every
Borel generically Haar-null subset of `ℝ` can be covered by countably many compact Lebesgue-null
sets.
-/
@[category research solved, AMS 3 28 54 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-290315/blob/8641b68d12220bd400f4ba5680ec2b196cc75009/Mathoverflow290315.lean#L2205"]
theorem mathoverflow_290315.parts.i :
    ¬ ∃ A : Set ℝ, MeasurableSet A ∧ GenHaarNull A ∧
      ¬ ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Proof of Conjecture 2 in [mathoverflow/290315](https://mathoverflow.net/questions/290315): there
exists a Borel, meager, Lebesgue-null subset of `ℝ` that is not generically Haar-null.
-/
@[category research solved, AMS 3 28 54 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-290315/blob/8641b68d12220bd400f4ba5680ec2b196cc75009/Mathoverflow290315.lean#L2213"]
theorem mathoverflow_290315.parts.ii :
    ∃ A : Set ℝ, MeasurableSet A ∧ IsMeagre A ∧ volume A = 0 ∧ ¬ GenHaarNull A := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Sharp analytic characterization resolving
[mathoverflow/290315](https://mathoverflow.net/questions/290315): an analytic set `A ⊆ ℝ` is
generically Haar-null if and only if `A` can be covered by countably many compact Lebesgue-null
sets.
-/
@[category research solved, AMS 3 28 54 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-290315/blob/8641b68d12220bd400f4ba5680ec2b196cc75009/Mathoverflow290315.lean#L2170"]
theorem mathoverflow_290315.variants.analytic_iff {A : Set ℝ} (hA : AnalyticSet A) :
    GenHaarNull A ↔
      ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Borel-hull identity for [mathoverflow/290315](https://mathoverflow.net/questions/290315): a subset
`A ⊆ ℝ` is contained in a Borel generically Haar-null set if and only if `A` is covered by countably
many closed Lebesgue-null sets (settling on `ℝ` the open problem of Banakh, Głąb, Jabłońska, and
Swaczyna, *Dissertationes Math.* 564, 2021).
-/
@[category research solved, AMS 3 28 54 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-290315/blob/8641b68d12220bd400f4ba5680ec2b196cc75009/Mathoverflow290315.lean#L2187"]
theorem mathoverflow_290315.variants.borel_hull_closed {A : Set ℝ} :
    (∃ B : Set ℝ, MeasurableSet B ∧ A ⊆ B ∧ GenHaarNull B) ↔
      ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n) ∧ volume (F n) = 0) ∧ A ⊆ ⋃ n, F n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Complete classification of Dodos's trichotomy for Borel subsets of `ℝ` accompanying
[mathoverflow/290315](https://mathoverflow.net/questions/290315): `testMeasures A` is empty iff
`volume A ≠ 0`, dense and meager iff `volume A = 0` and `¬ CoveredByCompactNull A`, and comeager
iff `CoveredByCompactNull A`.
-/
@[category research solved, AMS 3 28 54 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-290315/blob/8641b68d12220bd400f4ba5680ec2b196cc75009/Mathoverflow290315.lean#L2222"]
theorem mathoverflow_290315.variants.borel_trichotomy {A : Set ℝ} (hA : MeasurableSet A) :
    (testMeasures A = ∅ ↔ volume A ≠ 0) ∧
    (Dense (testMeasures A) ∧ IsMeagre (testMeasures A) ↔
      volume A = 0 ∧ ¬ CoveredByCompactNull A) ∧
    (GenHaarNull A ↔ CoveredByCompactNull A) := by
  sorry

end Mathoverflow290315
