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
# Problem 21.59

by A. Iranmanesh and F. Shirjian

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.59.
-/

@[expose] public section

namespace Kourovka.«21.59»

open CategoryTheory

/-- The irreducible complex characters of $G$, viewed as functions $G \to \mathbb{C}$. -/
def Irr (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | ∃ V : FDRep ℂ G, Simple V ∧ χ = V.character}

/--
The irreducible complex characters of $G$ and $H$ have the same degrees, with multiplicities:
there is a bijection between them preserving the degree $\chi(1)$.
-/
def SameDegrees (G : Type*) [Group G] (H : Type*) [Group H] : Prop :=
  ∃ bij : Irr G ≃ Irr H, ∀ χ : Irr G, (bij χ).val 1 = χ.val 1

/--
A finite group $G$ is *almost simple* if there is a nonabelian simple group $S$ such that
$\operatorname{Inn}(S) \leqslant G \leqslant \operatorname{Aut}(S)$, i.e. $G$ embeds into
$\operatorname{Aut}(S)$ and the image contains all inner automorphisms.
-/
def IsAlmostSimple (G : Type*) [Group G] : Prop :=
  ∃ (S : Type) (_ : Group S), Finite S ∧ IsSimpleGroup S ∧ (∃ a b : S, a * b ≠ b * a) ∧
    ∃ f : G →* MulAut S, Function.Injective f ∧ ∀ s : S, MulAut.conj s ∈ f.range

/--
For a finite group $G$, let $\chi_1(G)$ denote the totality of the degrees of all irreducible
complex characters of $G$ with allowance for their multiplicities. Suppose that $H$ is a finite
group with $\chi_1(H) = \chi_1(G)$.

a) If $G$ is an almost simple group, must $H$ be isomorphic to $G$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_59_a :
    ∀ (G : Type) (_ : Group G) (_ : Finite G), IsAlmostSimple G →
      ∀ (H : Type) (_ : Group H) (_ : Finite H), SameDegrees G H → Nonempty (G ≃* H) := by
  sorry

/-- A nonabelian finite simple group is almost simple. -/
@[category test, AMS 20]
theorem isAlmostSimple_of_isSimpleGroup (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (h : ∃ a b : S, a * b ≠ b * a) : IsAlmostSimple S := by
  refine ⟨S, inferInstance, inferInstance, inferInstance, h, MulAut.conj, ?_, fun s => ⟨s, rfl⟩⟩
  rw [injective_iff_map_eq_one]
  intro s hs
  have hc : s ∈ Subgroup.center S := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hx := congrArg (fun e : MulAut S => e x) hs
    simp only [MulAut.conj_apply, MulAut.one_apply] at hx
    rw [mul_inv_eq_iff_eq_mul] at hx
    exact hx.symm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with hbot | htop
  · rw [hbot] at hc
    exact hc
  · exfalso
    obtain ⟨a, b, hab⟩ := h
    have ha : a ∈ Subgroup.center S := htop ▸ Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.mp ha b).symm

/-- Every group has the same character degrees as itself. -/
@[category test, AMS 20]
theorem sameDegrees_self (G : Type*) [Group G] : SameDegrees G G :=
  ⟨Equiv.refl _, fun _ => rfl⟩

end Kourovka.«21.59»
