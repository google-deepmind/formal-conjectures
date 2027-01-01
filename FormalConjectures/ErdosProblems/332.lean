/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 332

*Reference:* [erdosproblems.com/332](https://www.erdosproblems.com/332)

A proposed two-colour characterization and related results, with a standalone Lean artifact,
are available [here](https://github.com/kgwdonkey/lean-math-proofs/tree/5584bcf/problems/erdos-332).
The proposed answer and its relationship to this open-ended question require mathematical review;
see also the related gap-threshold discussion in
[issue #12655](https://github.com/google-deepmind/formal-conjectures/issues/12655).
-/

@[expose] public section

namespace Erdos332

open Set

/--
The set of numbers $D(A)$ which occur infinitely often as $a_1 - a_2$ with $a_1, a_2 \in A$.
-/
noncomputable def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

/--
A set $S \subseteq \mathbb{Z}$ has bounded gaps if it is syndetic, meaning there is a uniform
bound $M$ such that every interval of length $M$ contains an element of $S$.
-/
def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

def erdos_332.answer : Set ℕ → Prop := sorry

/--
Let $A\subseteq \mathbb{N}$ and $D(A)$ be the set of those numbers which occur infinitely often as
$a_1 - a_2$ with $a_1, a_2\in A$. What conditions on $A$ are sufficient to ensure $D(A)$ has bounded
gaps?

The sufficient conditions are the unknown `erdos_332.answer`. In order to solve this problem one
has to provide what the sufficient conditions are, and proof that they imply the desired condition.
If the condition is a solution to the problem is up to human judgement.
-/
@[category research open, question value, AMS 11]
theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  sorry

-- TODO(firsching): formalize additional statements

section SufficientConditionVariant

open Filter

/-- Two finite arithmetic progressions sharing a common step scale `g`. -/
structure Block where
  a : ℤ
  b : ℤ
  p : ℤ
  q : ℤ
  L : ℤ
  R : ℤ

/-- Points of the two finite arithmetic progressions specified by `B` at step scale `g`. -/
def points (g : ℤ) (B : Block) : Set ℤ :=
  {t | (∃ i : ℤ, 0 ≤ i ∧ i ≤ B.L ∧ t = B.a + g * B.p * i) ∨
       (∃ j : ℤ, 0 ≤ j ∧ j ≤ B.R ∧ t = B.b + g * B.q * j)}

/-- `d` occurs as a cross-difference between the two progressions of `B` at step scale `g`. -/
def cross (g : ℤ) (B : Block) (d : ℤ) : Prop :=
  ∃ i j : ℤ, 0 ≤ i ∧ i ≤ B.L ∧ 0 ≤ j ∧ j ≤ B.R ∧
    (B.a + g * B.p * i) - (B.b + g * B.q * j) = d

/-- Integer formulation of the largest circular gap of the first `H`
residues `0,v,...,(H-1)v` modulo `q`. A gap bound `G` means that every
`G` consecutive integers contains one of these residues. -/
def gapCertificate (v q : ℤ) (H : ℕ) (G : ℤ) : Prop :=
  0 < G ∧ ∀ t : ℤ, ∃ j : ℕ, j < H ∧ ∃ z : ℤ,
    t ≤ v * j + q * z ∧ v * j + q * z < t + G

/-- `A` approximates the sequence of two-progression blocks `B` at scale `g` within error `C`. -/
def approximates (A : Set ℕ) (g C : ℤ) (B : ℕ → Block) : Prop :=
  ∀ n, ∀ u ∈ points g (B n), ∃ a ∈ A, |(a : ℤ) - u| ≤ C

/-- The exact integer numerator of the largest circular gap. -/
noncomputable def maxGapNumerator (v q : ℤ) (H : ℕ) : ℕ := by
  classical
  exact if h : ∃ G : ℕ, gapCertificate v q H G then Nat.find h else 0

/-- The normalized circular gap `maxGapNumerator v q H / q`. -/
noncomputable def circularGap (v q : ℤ) (H : ℕ) : ℝ := (maxGapNumerator v q H : ℝ) / q

/-- The residue `(B.a - B.b) % g` separating the two progression bases modulo `g`. -/
def residue (g : ℤ) (B : Block) : ℤ := (B.a - B.b) % g

/-- Length of the overlap between the convex hulls of the two progressions
(with optional shift `r`). -/
noncomputable def hullOverlap (g : ℤ) (B : Block) (r : ℤ := 0) : ℝ :=
  max 0 (min ((B.a : ℝ) + g * B.p * B.L) ((B.b : ℝ) + r + g * B.q * B.R) -
    max (B.a : ℝ) ((B.b : ℝ) + r))

/-- Finite circular-gap hull test for a single block `B` at scale `g` and depth `H`. -/
def finiteHullTest (g : ℤ) (H : ℕ) (B : Block) : Prop :=
  ∃ v : ℤ, B.q ∣ B.p * v - 1 ∧
    circularGap v B.q H ≤ hullOverlap g B (residue g B) / ((g : ℝ) * B.p * B.q)

/-- Regularity and approximation hypotheses for a sequence of two-progression blocks `B`. -/
def regularModels (A : Set ℕ) (g C : ℤ) (B : ℕ → Block) : Prop :=
  0 < g ∧ 0 ≤ C ∧
  (∀ n, 0 < (B n).p) ∧ (∀ n, 0 < (B n).q) ∧
  (∀ n, IsCoprime (B n).p (B n).q) ∧
  (∀ n, 0 ≤ (B n).L) ∧ (∀ n, 0 ≤ (B n).R) ∧
  Tendsto (fun n => (B n).p) atTop atTop ∧
  Tendsto (fun n => (B n).q) atTop atTop ∧
  Tendsto (fun n => min (B n).a (B n).b) atTop atTop ∧
  approximates A g C B

/-- Sufficient progression condition: regular two-progression approximations satisfying
either bounded-contact positive hull overlap or the finite circular-gap hull test. -/
def sufficientCondition (A : Set ℕ) : Prop :=
  ∃ (g C : ℤ) (B : ℕ → Block), regularModels A g C B ∧
    ((∃ (K : ℤ) (δ : ℝ), 0 < δ ∧ ∃ᶠ n in atTop,
        δ ≤ hullOverlap g (B n) / ((g : ℝ) * (B n).p * (B n).q) ∧
          ∃ r : ℤ, |r| ≤ K ∧ cross g (B n) r) ∨
      (∃ H : ℕ, 0 < H ∧ ∃ᶠ n in atTop, finiteHullTest g H (B n)))

/--
Sufficient condition variant of Erdős Problem 332: if $A \subseteq \mathbb{N}$ satisfies
`sufficientCondition` (regular two-progression block approximations satisfying either
bounded-contact positive hull overlap or a finite circular-gap hull test), then the set $D(A)$
of numbers occurring infinitely often as $a_1 - a_2$ with $a_1, a_2 \in A$ has bounded gaps.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000060&version=1"]
theorem erdos_332.variants.sufficient_condition (A : Set ℕ) :
    sufficientCondition A → HasBoundedGaps (D_A A) := by
  sorry

end SufficientConditionVariant

end Erdos332
