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
# Problem 20.43

by S. Kionke and E. Schesler

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.43.
-/

@[expose] public section

namespace Kourovka.«20.43»

/--
A family of groups $(G_i)_{i \in \iota}$ is *uniformly amenable* if there is a function
$m : \mathbb{R}_{>0} \times \mathbb{N} \to \mathbb{N}$ such that for every $\varepsilon > 0$, every
$i \in \iota$ and every finite subset $S \subseteq G_i$, there is a nonempty finite subset
$F \subseteq G_i$ with $|F| \le m(\varepsilon, |S|)$ and $|SF| \le (1 + \varepsilon) |F|$.
-/
def IsUniformlyAmenableFamily {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] : Prop :=
  ∃ m : ℝ → ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∀ (i : ι) (S : Finset (G i)),
    ∃ F : Finset (G i), F.Nonempty ∧ F.card ≤ m ε S.card ∧
      (({g | ∃ s ∈ S, ∃ f ∈ F, s * f = g} : Set (G i)).ncard : ℝ) ≤ (1 + ε) * F.card

/--
A family of groups $(G_i)_{i \in \iota}$ *satisfies a common group law* if there is a nontrivial
word $w$ in the free group on countably many generators such that $w$ evaluates to $1$ at every
tuple of elements of every $G_i$.
-/
def SatisfiesCommonLaw {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] : Prop :=
  ∃ w : FreeGroup ℕ, w ≠ 1 ∧ ∀ (i : ι) (v : ℕ → G i), FreeGroup.lift v w = 1

/--
Is every family of finite groups satisfying a common group law uniformly amenable?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_43 :
    ∀ (ι : Type) (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      SatisfiesCommonLaw G → IsUniformlyAmenableFamily G := by
  sorry

/-- A family of groups of exponent dividing $n > 0$ satisfies the common law $x^n$. -/
@[category test, AMS 20]
theorem satisfiesCommonLaw_of_pow_eq_one {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    {n : ℕ} (hn : n ≠ 0) (h : ∀ (i : ι) (g : G i), g ^ n = 1) : SatisfiesCommonLaw G := by
  refine ⟨FreeGroup.of 0 ^ n, ?_, fun i v => ?_⟩
  · intro hw
    have := congrArg (FreeGroup.lift fun _ : ℕ => Multiplicative.ofAdd (1 : ℤ)) hw
    simp only [map_pow, FreeGroup.lift_apply_of, map_one] at this
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ofAdd_eq_one] at this
    exact hn (by exact_mod_cast this)
  · rw [map_pow, FreeGroup.lift_apply_of]
    exact h i _

/-- A family consisting of a single finite group is uniformly amenable: take $F$ to be the
whole group. -/
@[category test, AMS 20]
theorem isUniformlyAmenableFamily_unique (G : Type) [Group G] [Fintype G] :
    IsUniformlyAmenableFamily (fun _ : Unit => G) := by
  classical
  refine ⟨fun _ _ => Fintype.card G,
    fun ε hε _ S => ⟨Finset.univ, Finset.univ_nonempty, le_rfl, ?_⟩⟩
  have h1 : ({g | ∃ s ∈ S, ∃ f ∈ (Finset.univ : Finset G), s * f = g} : Set G).ncard ≤
      Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have h2 : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  simp only [Finset.card_univ]
  nlinarith [(Nat.cast_le (α := ℝ)).mpr h1]

end Kourovka.«20.43»
