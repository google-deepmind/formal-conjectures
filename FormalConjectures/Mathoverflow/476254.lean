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
# Mathoverflow 476254

Do asymptotically almost all isomorphism classes of finite semigroups of order $n$
([OEIS A027851](https://oeis.org/A027851)) contain a two-sided zero element (Question (1)), or at
least a left-zero or right-zero element (Question (2))?

The question was posed on August 2, 2024 (unedited), as a natural weakening of the conjecture that
almost all isomorphism classes of finite semigroups are $3$-nilpotent
([mathoverflow/357489](https://mathoverflow.net/questions/357489)); the author also noted that
replacing isomorphism by equivalence up to isomorphism and anti-isomorphism
([OEIS A001423](https://oeis.org/A001423)) yields equivalent statements. The answer to both (1)
and (2) is **yes**: combining minimal-ideal Rees-quotient and Green's local-identity action
compression with a self-contained first-principles upper bound $L(N) \le N^{N / 3} F_0(N)$ on the
number of labelled semigroups of order $N$ ([OEIS A023814](https://oeis.org/A023814)), where
$F_0(N) = \max_{1 \le m < N} m^{(N - m)^2}$, the ratio of zero-free to with-zero isomorphism
classes decays at most as $\exp(-(1 / 2) n \log n) = n^{-n / 2}$ for all sufficiently large $n$.

*Reference:* [mathoverflow/476254](https://mathoverflow.net/questions/476254) asked by
[*Dennis Sweeney*](https://mathoverflow.net/users/285346/dennis-sweeney)
-/

@[expose] public section

namespace Mathoverflow476254

open Filter
open scoped Topology

/-- An associative binary operation on `Fin n`. -/
def Assoc {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ a b c, op (op a b) c = op a (op b c)

/-- The operation has a two-sided zero element. -/
def HasZero {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∃ z, ∀ a, op a z = z ∧ op z a = z

/-- The operation has a left-zero or right-zero element. -/
def HasLeftOrRightZero {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  (∃ z, ∀ a, op z a = z) ∨ (∃ z, ∀ a, op a z = z)

/-- Two binary operations on `Fin n` are isomorphic. -/
def Iso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (op a b) = op' (σ a) (σ b)

/-- Two binary operations on `Fin n` are equivalent up to isomorphism or anti-isomorphism. -/
def IsoOrAntiIso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  Iso op op' ∨ Iso op (fun a b => op' b a)

/-- The number of isomorphism classes of semigroups of order `n` (OEIS A027851). -/
noncomputable def classes (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => Iso s.1 t.1)

/-- The number of isomorphism classes of semigroups of order `n` containing a two-sided zero. -/
noncomputable def classesWithZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} => Iso s.1 t.1)

/-- The number of isomorphism classes of semigroups of order `n` without a two-sided zero. -/
noncomputable def classesNoZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op} => Iso s.1 t.1)

/-- The number of isomorphism classes of semigroups of order `n` containing a left or right zero. -/
noncomputable def classesWithLeftOrRightZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasLeftOrRightZero op} =>
    Iso s.1 t.1)

/-- The number of equivalence classes (up to isomorphism and anti-isomorphism) of semigroups of
order `n` (OEIS A001423). -/
noncomputable def equivClasses (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => IsoOrAntiIso s.1 t.1)

/-- The number of equivalence classes (up to isomorphism and anti-isomorphism) of semigroups of
order `n` containing a two-sided zero element. -/
noncomputable def equivClassesWithZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} =>
    IsoOrAntiIso s.1 t.1)

/-- The `3`-nilpotent main factor `F₀(N) = max_{1 ≤ m < N} m ^ ((N - m) ^ 2)`. -/
def F0 (N : ℕ) : ℕ :=
  (Finset.Ico 1 N).sup fun m => m ^ ((N - m) ^ 2)

/-- The finite set of all labelled semigroups (associative binary operations) on `Fin N`
(OEIS A023814). -/
noncomputable def allSemigroups (N : ℕ) : Finset (Fin N → Fin N → Fin N) :=
  letI := Classical.decPred (@Assoc N)
  Finset.univ.filter Assoc

set_option linter.style.formal_proof_palomar false in
/-- Question (1) of MathOverflow 476254: asymptotically almost all isomorphism classes of finite
semigroups of order `n` contain a two-sided zero element. -/
@[category research solved, question, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-476254/blob/3c9ad765d08fafbaaa7d5e919a88f253e2360742/Mathoverflow476254.lean#L2004"]
theorem mathoverflow_476254 :
    Tendsto (fun n => (classesWithZero n : ℝ) / (classes n : ℝ)) atTop (nhds 1) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Question (2) of MathOverflow 476254: asymptotically almost all isomorphism classes of finite
semigroups of order `n` contain a left-zero or right-zero element. -/
@[category research solved, question, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-476254/blob/3c9ad765d08fafbaaa7d5e919a88f253e2360742/Mathoverflow476254.lean#L2031"]
theorem mathoverflow_476254.variants.left_or_right_zero :
    Tendsto (fun n => (classesWithLeftOrRightZero n : ℝ) / (classes n : ℝ)) atTop (nhds 1) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Super-exponential decay of zero-free isomorphism classes: for all sufficiently large `n`,
`classesNoZero n / classesWithZero n ≤ exp (-(1 / 2) * n * log n)`. -/
@[category research solved, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-476254/blob/3c9ad765d08fafbaaa7d5e919a88f253e2360742/Mathoverflow476254.lean#L1609"]
theorem mathoverflow_476254.variants.no_zero_ratio_bound : ∀ᶠ n : ℕ in atTop,
    (classesNoZero n : ℝ) / (classesWithZero n : ℝ) ≤
      Real.exp (-(1 / 2) * (n : ℝ) * Real.log n) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Asymptotically almost all equivalence classes (up to isomorphism and anti-isomorphism) of
finite semigroups of order `n` contain a two-sided zero element. -/
@[category research solved, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-476254/blob/3c9ad765d08fafbaaa7d5e919a88f253e2360742/Mathoverflow476254.lean#L2098"]
theorem mathoverflow_476254.variants.equiv_classes :
    Tendsto (fun n => (equivClassesWithZero n : ℝ) / (equivClasses n : ℝ)) atTop (nhds 1) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Self-contained first-principles upper bound on the number of labelled semigroups on `Fin N`:
for all sufficiently large `N`, `|(allSemigroups N).card| ≤ N ^ (N / 3) * F0 N`. -/
@[category research solved, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-476254/blob/3c9ad765d08fafbaaa7d5e919a88f253e2360742/Mathoverflow476254/LabelledUpper.lean#L8637"]
theorem mathoverflow_476254.variants.labelled_semigroups_upper : ∀ᶠ N : ℕ in atTop,
    ((allSemigroups N).card : ℝ) ≤ (N : ℝ) ^ ((N : ℝ) / 3) * (F0 N : ℝ) := by
  sorry

end Mathoverflow476254
