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
# Problem 21.71

by D. Kielak

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.71.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Kourovka.«21.71»

/--
A representation $A$ of $G$ over $k$ is a *finitely generated free* $k[G]$-module if it is free
and finitely generated as a module over the group algebra $k[G]$.
-/
def IsFGFree (k : Type*) [Field k] (G : Type*) [Group G] (A : Rep k G) : Prop :=
  Module.Free (MonoidAlgebra k G) A.ρ.asModule ∧ Module.Finite (MonoidAlgebra k G) A.ρ.asModule

/--
A group $G$ is of *type $\mathrm{FL}(k)$* if the trivial $k[G]$-module $k$ admits a finite
resolution by finitely generated free $k[G]$-modules: some projective resolution is bounded and
consists of finitely generated free modules.
-/
def IsTypeFL (k : Type*) [Field k] (G : Type*) [Group G] : Prop :=
  ∃ P : ProjectiveResolution (Rep.trivial k G k),
    (∃ N : ℕ, ∀ i : ℕ, N < i → IsZero (P.complex.X i)) ∧
      ∀ i : ℕ, IsFGFree k G (P.complex.X i)

/--
The Euler characteristic of $G$ over a field $k$: the alternating sum
$\sum_i (-1)^i \dim_k H_i(G; k)$.
-/
noncomputable def eulerChar (k : Type) [Field k] (G : Type) [Group G] : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
    (Module.finrank k (groupHomology (k := k) (G := G) (Rep.trivial k G k) i) : ℤ)

/--
Does there exist a group of type $\mathrm{FL}(F_1)$ and of type $\mathrm{FL}(F_2)$ for two
fields $F_1$ and $F_2$ whose Euler characteristics over $F_1$ and over $F_2$ differ?
-/
@[category research open, question, AMS 18 20]
theorem kourovka_21_71 :
    ∃ (G : Type) (_ : Group G) (F₁ F₂ : Type) (_ : Field F₁) (_ : Field F₂),
      IsTypeFL F₁ G ∧ IsTypeFL F₂ G ∧ eulerChar F₁ G ≠ eulerChar F₂ G := by
  sorry

/-- The degree-$0$ term of the alternating sum defining the Euler characteristic has sign $+1$. -/
@[category test, AMS 20]
theorem neg_one_pow_zero : (-1 : ℤ) ^ 0 = 1 := by
  simp

/-- A group of type $\mathrm{FL}(k)$ has a bounded resolution by finitely generated free
modules. -/
@[category test, AMS 20]
theorem IsTypeFL.bounded {k : Type*} [Field k] {G : Type*} [Group G] (h : IsTypeFL k G) :
    ∃ P : ProjectiveResolution (Rep.trivial k G k),
      ∃ N : ℕ, ∀ i : ℕ, N < i → IsZero (P.complex.X i) := by
  obtain ⟨P, ⟨N, hN⟩, -⟩ := h
  exact ⟨P, N, hN⟩

end Kourovka.«21.71»
