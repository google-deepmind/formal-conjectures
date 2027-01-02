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
# Is the trinomial closure of the real solvable numbers real closed?

Let $L$ be the field of real algebraic numbers whose Galois closure over $\mathbb{Q}$ has
solvable Galois group. Let $M$ be the smallest subfield of $\mathbb{R}$ containing $L$ and
closed under real roots of trinomials $x^n + ax + b$ with $n \ge 2$ and $a, b \in M$.
The question asks whether $M$ is the field of all real algebraic numbers.

*Reference:* [MathOverflow 518307](https://mathoverflow.net/questions/518307), asked by
[Jayyswan](https://mathoverflow.net/users/604359/jayyswan).
-/

@[expose] public section

namespace Mathoverflow518307

/-- The set of real algebraic numbers whose Galois closure over `ℚ` has solvable Galois
group.

The algebraicity condition is necessary: the minimal polynomial of a transcendental number is
`0`, whose Galois group is trivial and hence solvable. -/
def realSolvable : Set ℝ :=
  {x | IsAlgebraic ℚ x ∧ Group.IsSolvable (minpoly ℚ x).Gal}

/-- A subfield `F` of `ℝ` is closed under real roots of trinomials `x ^ n + a * x + b` with
`n ≥ 2` and `a, b ∈ F`. -/
def IsTrinomialClosed (F : Subfield ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a ∈ F, ∀ b ∈ F, ∀ τ : ℝ, τ ^ n + a * τ + b = 0 → τ ∈ F

/-- The smallest subfield of `ℝ` containing `realSolvable` and closed under real roots of
trinomials. -/
noncomputable def trinomialClosure : Subfield ℝ :=
  sInf {F : Subfield ℝ | realSolvable ⊆ F ∧ IsTrinomialClosed F}

/-- The whole field `ℝ` is closed under real roots of trinomials. -/
@[category test, AMS 12]
theorem isTrinomialClosed_top : IsTrinomialClosed ⊤ := by
  intro _ _ _ _ _ _ _ _
  exact Subfield.mem_top _

/-- The trinomial closure contains every real solvable number. -/
@[category test, AMS 12]
theorem realSolvable_subset_trinomialClosure : realSolvable ⊆ trinomialClosure := by
  intro x hx
  change x ∈ sInf {F : Subfield ℝ | realSolvable ⊆ F ∧ IsTrinomialClosed F}
  rw [Subfield.mem_sInf]
  exact fun F hF => hF.1 hx

/-- The trinomial closure is closed under real roots of trinomials. -/
@[category test, AMS 12]
theorem isTrinomialClosed_trinomialClosure : IsTrinomialClosed trinomialClosure := by
  intro n hn a ha b hb τ hτ
  change a ∈ sInf {F : Subfield ℝ | realSolvable ⊆ F ∧ IsTrinomialClosed F} at ha
  change b ∈ sInf {F : Subfield ℝ | realSolvable ⊆ F ∧ IsTrinomialClosed F} at hb
  change τ ∈ sInf {F : Subfield ℝ | realSolvable ⊆ F ∧ IsTrinomialClosed F}
  rw [Subfield.mem_sInf] at ha hb ⊢
  exact fun F hF => hF.2 n hn a (ha F hF) b (hb F hF) τ hτ

/-- Every rational number is real solvable. -/
@[category test, AMS 11 12]
theorem rat_mem_realSolvable (q : ℚ) : (q : ℝ) ∈ realSolvable := by
  change IsAlgebraic ℚ (q : ℝ) ∧ Group.IsSolvable (minpoly ℚ (q : ℝ)).Gal
  constructor
  · exact isAlgebraic_algebraMap q
  · change Group.IsSolvable (minpoly ℚ (algebraMap ℚ ℝ q)).Gal
    rw [minpoly.eq_X_sub_C_of_algebraMap_inj q (algebraMap ℚ ℝ).injective]
    infer_instance

/-- The trinomial closure of the real solvable numbers is the field of all real algebraic
numbers. -/
@[category research open, question, AMS 11 12]
theorem trinomialClosure_is_real_algebraic :
    ∀ x : ℝ, x ∈ trinomialClosure ↔ IsAlgebraic ℚ x := by
  sorry

end Mathoverflow518307
