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
# Problem 21.127

by I. Soroko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.127
(with definitions from Problem 18.40).
-/

@[expose] public section

namespace Kourovka.«21.127»

/--
The right-angled Artin group $A(Gamma)$ associated to a simple graph $Gamma$ on vertex set $V$:
the group presented by generators $V$ and commutation relators $[u, v] = u v u^{-1} v^{-1}$ for
each edge ${u, v}$ of $Gamma$.
-/
def RightAngledArtinGroup {V : Type*} (Γ : SimpleGraph V) : Type _ :=
  PresentedGroup {r : FreeGroup V | ∃ u v : V, Γ.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

instance {V : Type*} (Γ : SimpleGraph V) : Group (RightAngledArtinGroup Γ) :=
  inferInstanceAs (Group (PresentedGroup _))

/-- An element $g in G$ is a product of $k$ commutators $[a, b] = a b a^{-1} b^{-1}$. -/
def IsProdOfCommutators {G : Type*} [Group G] (k : ℕ) (g : G) : Prop :=
  ∃ l : List (G × G), l.length = k ∧ (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = g

/--
The commutator length $operatorname{cl}(g)$ of $g in [G, G]$ is the least number of commutators
in $G$ whose product is $g$.
-/
noncomputable def commutatorLength {G : Type*} [Group G] (g : G) : ℕ :=
  sInf {k : ℕ | IsProdOfCommutators k g}

/--
The stable commutator length $operatorname{scl}(g) = lim_{n 	o infty} operatorname{cl}(g^n) / n$,
equivalently (by subadditivity) $inf_{n ge 1} operatorname{cl}(g^n) / n$.
-/
noncomputable def stableCommutatorLength {G : Type*} [Group G] (g : G) : ℝ :=
  ⨅ n : ℕ+, (commutatorLength (g ^ (n : ℕ)) : ℝ) / (n : ℝ)

/--
Let $G$ be a right-angled Artin group. Is the stable commutator length $operatorname{scl}(g)$ a
rational number for every $g in [G, G]$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_127 :
    ∀ (V : Type) (_ : Finite V) (Γ : SimpleGraph V) (g : RightAngledArtinGroup Γ),
      g ∈ commutator (RightAngledArtinGroup Γ) →
      ∃ q : ℚ, stableCommutatorLength g = (q : ℝ) := by
  sorry

/-- The identity element has commutator length $0$. -/
@[category test, AMS 20]
theorem commutatorLength_one (G : Type*) [Group G] : commutatorLength (1 : G) = 0 := by
  rw [commutatorLength]
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨[], rfl, rfl⟩

/-- The identity element has stable commutator length $0$. -/
@[category test, AMS 20]
theorem stableCommutatorLength_one (G : Type*) [Group G] :
    stableCommutatorLength (1 : G) = 0 := by
  simp only [stableCommutatorLength, one_pow, commutatorLength_one, Nat.cast_zero, zero_div]
  exact ciInf_const

/-- Any single commutator has commutator length at most $1$. -/
@[category test, AMS 20]
theorem commutatorLength_commutator_le_one {G : Type*} [Group G] (a b : G) :
    commutatorLength (a * b * a⁻¹ * b⁻¹) ≤ 1 := by
  exact Nat.sInf_le ⟨[(a, b)], rfl, by simp⟩

end Kourovka.«21.127»
