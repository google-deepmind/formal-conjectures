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
# Subgroups of $\mathbb{Z}^\omega$ with free duals of large rank

Kourovka Notebook Problem 21.13 asks whether $\mathbb{Z}^\omega$ has a subgroup whose dual is
free abelian of rank strictly larger than $2^{\aleph_0}$.

The group $\mathbb{Z}^\omega$ is the additive group of all integer sequences, with coordinatewise
addition. The dual of a subgroup $H$ is the group $\mathrm{Hom}(H, \mathbb{Z})$ of additive maps
from $H$ to $\mathbb{Z}$. An abelian group is free abelian of rank $\kappa$ when it is isomorphic
to the direct sum of $\kappa$ copies of $\mathbb{Z}$.

Bergman constructed a subgroup of $\mathbb{Z}^\omega$ whose dual is free abelian of rank
$2^{\aleph_0}$. The largest possible free dual rank is $2^{2^{\aleph_0}}$, because
$\mathbb{Z}^\omega$ has cardinality $2^{\aleph_0}$. The December 2026 Kourovka Notebook lists
Problem 21.13 with no solution comment. Bergman still records the same question as open in
August 2026. The question has since been answered affirmatively: some subgroup of
$\mathbb{Z}^\omega$ has dual free abelian of rank $2^{2^{\aleph_0}}$, which is strictly larger
than $2^{\aleph_0}$ [Nil26].

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.13.
- [Be12] G. M. Bergman, *More abelian groups with free duals*, Portugaliae Math. **69**
  (2012), 69--84. arXiv:1104.3827. Question 11.
- [Be26] G. M. Bergman, *Some questions for possible submission to the next Kourovka
  notebook*, arXiv:1904.04298v2, 2026. Question 9.
- [Nil26] Nilradical, *Kourovka 21.13*, December 12, 2026.
  [result](https://nilradical.ai/results/kourovka-21-13/),
  [formalization](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem2113/Dual.lean#L72).
-/

@[expose] public section

open Cardinal

namespace Kourovka.«21_13»

/-- $\mathbb{Z}^\omega$ is the additive group of all integer sequences. -/
abbrev ZOmega :=
  ℕ → ℤ

/-- The dual of a subgroup $H \le \mathbb{Z}^\omega$ is $\mathrm{Hom}(H, \mathbb{Z})$. -/
abbrev DualGroup (H : AddSubgroup ZOmega) :=
  H →+ ℤ

/-- An abelian group is free abelian of rank $\kappa$ if it is isomorphic to the direct sum of
$\kappa$ copies of $\mathbb{Z}$. -/
def IsFreeAbelianOfRank (A : Type*) [AddCommGroup A] (κ : Cardinal) : Prop :=
  ∃ ι : Type, Cardinal.mk ι = κ ∧ Nonempty (A ≃+ (ι →₀ ℤ))

/-- The group $\mathbb{Z}$ is free abelian of rank $1$. -/
@[category test, AMS 20]
theorem isFreeAbelianOfRank_int : IsFreeAbelianOfRank ℤ 1 := by
  refine ⟨PUnit, ?_, ⟨(Finsupp.uniqueAddEquiv (M := ℤ) PUnit.unit).symm⟩⟩
  simp

/-- The trivial group is free abelian of rank $0$. -/
@[category test, AMS 20]
theorem isFreeAbelianOfRank_punit : IsFreeAbelianOfRank PUnit 0 := by
  refine ⟨Empty, mk_empty, ⟨?_⟩⟩
  refine
    { toFun := fun _ => 0
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun f => Finsupp.ext fun x => Empty.elim x
      map_add' := fun _ _ => (add_zero (0 : Empty →₀ ℤ)).symm }

/-- The dual of the zero subgroup is trivial. -/
@[category test, AMS 20]
theorem dualGroup_bot_subsingleton :
    Subsingleton (DualGroup (⊥ : AddSubgroup ZOmega)) := by
  constructor
  intro f g
  ext x
  have hx : x = 0 := Subsingleton.elim _ _
  simp [hx]

/-- The group $\mathbb{Z}^\omega$ has cardinality $2^{\aleph_0}$. -/
@[category test, AMS 20]
theorem mk_zOmega : Cardinal.mk ZOmega = 𝔠 := by
  rw [mk_arrow, mk_int, mk_nat, lift_aleph0, aleph0_power_aleph0]

/--
Does $\mathbb{Z}^\omega$ have a subgroup whose dual is free abelian of rank strictly larger
than $2^{\aleph_0}$? The largest possible such rank is $2^{2^{\aleph_0}}$.

The answer is yes: some subgroup has dual free abelian of rank $2^{2^{\aleph_0}}$ [Nil26].
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_13 :
    ∃ H : AddSubgroup ZOmega, ∃ κ : Cardinal, 𝔠 < κ ∧
      IsFreeAbelianOfRank (DualGroup H) κ := by
  sorry

end Kourovka.«21_13»
