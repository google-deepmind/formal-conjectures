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
# Problem 15.85

by Yu. V. Sosnovskiĭ

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.85.
-/

@[expose] public section

namespace Kourovka.«15.85»

open scoped commutatorElement

/--
$G$ has an ascending series of normal subgroups from $1$ to $G$ whose successive factors satisfy
`step`. At limit ordinals the series is the union of the preceding terms. Repetitions are allowed
when `step` holds for equal subgroups.
-/
def HasAscendingNormalSeries (G : Type) [Group G]
    (step : Subgroup G → Subgroup G → Prop) : Prop :=
  ∃ (α : Ordinal.{0}) (H : Ordinal.{0} → Subgroup G),
    H 0 = ⊥ ∧ H α = ⊤ ∧ Monotone H ∧
    (∀ β ≤ α, (H β).Normal) ∧
    (∀ β < α, step (H β) (H (Order.succ β))) ∧
    (∀ β ≤ α, Order.IsSuccLimit β → H β = ⨆ (γ : Ordinal.{0}) (_ : γ < β), H γ)

/-- A group is *hyperabelian* if it has an ascending series of normal subgroups with abelian
factors. -/
def IsHyperabelian (G : Type) [Group G] : Prop :=
  HasAscendingNormalSeries G (fun N K => ⁅K, K⁆ ≤ N)

/-- A group is *hypercentral* if it has an ascending central series reaching the whole group. -/
def IsHypercentral (G : Type) [Group G] : Prop :=
  HasAscendingNormalSeries G (fun N K => ⁅K, ⊤⁆ ≤ N)

/--
A torsion-free group all of whose subgroups are subnormal is nilpotent (H. Smith, Arch. Math., 76,
no. 1 (2001), 1–6). Is a torsion-free group with the normalizer condition hyperabelian?

A group satisfies the normalizer condition if every proper subgroup is properly contained in its
normalizer.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_85.parts.i :
    ∀ (G : Type) [Group G], Monoid.IsTorsionFree G → NormalizerCondition G →
      IsHyperabelian G := by
  sorry

/--
A torsion-free group all of whose subgroups are subnormal is nilpotent (H. Smith, Arch. Math., 76,
no. 1 (2001), 1–6). Is a torsion-free group with the normalizer condition hypercentral?

A group satisfies the normalizer condition if every proper subgroup is properly contained in its
normalizer.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_85.parts.ii :
    ∀ (G : Type) [Group G], Monoid.IsTorsionFree G → NormalizerCondition G →
      IsHypercentral G := by
  sorry

/-- Every hypercentral group is hyperabelian. -/
@[category test, AMS 20]
theorem isHyperabelian_of_isHypercentral {G : Type} [Group G] (h : IsHypercentral G) :
    IsHyperabelian G := by
  obtain ⟨α, H, h0, hα, hm, hn, hs, hl⟩ := h
  refine ⟨α, H, h0, hα, hm, hn, ?_, hl⟩
  intro β hβ
  exact (Subgroup.commutator_mono le_rfl le_top).trans (hs β hβ)

end Kourovka.«15.85»
