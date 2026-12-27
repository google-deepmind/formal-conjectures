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
# Problem 20.65

by A. Moretó

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.65.
-/

@[expose] public section

namespace Kourovka.«20.65»

/--
The field $\mathbb{Q}(\chi)$ obtained by adjoining to $\mathbb{Q}$ all the values of the character
of a finite-dimensional complex representation $V$.
-/
noncomputable def characterField {G : Type*} [Group G] (V : FDRep ℂ G) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range fun g : G => V.character g)

/--
A finite group $G$ is *$k$-rational* if $|\mathbb{Q}(\chi) : \mathbb{Q}|$ divides $k$ for every
irreducible complex character $\chi$ of $G$.
-/
def IsKRational (k : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ V : FDRep ℂ G, CategoryTheory.Simple V →
    Module.finrank ℚ (characterField V) ∣ k

/--
The group $G$ has a cyclic composition factor of order $p$: there are subnormal subgroups
$K \leqslant H$ of $G$ with $K$ normal in $H$ and $H / K$ cyclic of order $p$.
-/
def HasCyclicCompositionFactorOfOrder (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ (H K : Subgroup G) (_ : K ≤ H) (_ : H.IsSubnormal) (hN : (K.subgroupOf H).Normal),
    haveI := hN
    IsCyclic (↥H ⧸ K.subgroupOf H) ∧ Nat.card (↥H ⧸ K.subgroupOf H) = p

/--
Does there exist a real-valued function $f$ such that if $p$ is the order of a cyclic composition
factor of a $k$-rational group $G$, then $p \leqslant f(k)$?

The parameter $k$ is restricted to positive integers, as in the Notebook. At $k = 0$,
$\mathrm{IsKRational}(0, G)$ would hold for every finite group, since every natural number
divides zero, and the cyclic groups of prime order would then force $p \le f(0)$ for every prime
$p$.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_65 :
    ∃ f : ℕ → ℝ, ∀ (k : ℕ), 0 < k → ∀ (G : Type) [Group G] [Finite G], IsKRational k G →
      ∀ p : ℕ, p.Prime → HasCyclicCompositionFactorOfOrder G p → (p : ℝ) ≤ f k := by
  sorry

/-- For a trivial group $G$, the character field $\mathbb{Q}(\chi)$ of every representation is
$\mathbb{Q}$, since the only group element is $1$ and $\chi(1) = \dim V$. -/
@[category test, AMS 20]
theorem characterField_trivial (G : Type) [Group G] [Subsingleton G] (V : FDRep ℂ G) :
    characterField V = ⊥ := by
  apply le_antisymm
  · rw [characterField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    have hg : g = 1 := Subsingleton.elim _ _
    simp only [hg, FDRep.char_one]
    exact IntermediateField.natCast_mem _ _
  · exact bot_le

end Kourovka.«20.65»
