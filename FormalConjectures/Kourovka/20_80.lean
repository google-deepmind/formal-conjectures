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
# Problem 20.80

by G. Qian

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.80.
-/

@[expose] public section

namespace Kourovka.«20.80»

open CategoryTheory

/-- The irreducible complex characters of $G$, viewed as functions $G \to \mathbb{C}$. -/
def Irr (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | ∃ V : FDRep ℂ G, Simple V ∧ χ = V.character}

/--
The character of $G$ induced from a function $\lambda$ on a subgroup $H \leqslant G$:
$$\lambda^G(g) = \frac{1}{|H|} \sum_{x \in G,\ x^{-1} g x \in H} \lambda(x^{-1} g x).$$
-/
noncomputable def inducedClassFunction {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    (lam : H → ℂ) (g : G) : ℂ :=
  haveI := Classical.decPred (· ∈ H)
  (Nat.card H : ℂ)⁻¹ *
    ∑ x : G, if hx : x⁻¹ * g * x ∈ H then lam ⟨x⁻¹ * g * x, hx⟩ else 0

/--
An irreducible complex character $\chi$ of $G$ is *monomial* if it is induced by a linear
character of a subgroup of $G$.
-/
def IsMonomial {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∃ (H : Subgroup G) (lam : H →* ℂˣ), χ = inducedClassFunction H (fun h => (lam h : ℂ))

/--
An irreducible complex character $\chi$ of $G$ is a *$P$-character* if it is a constituent of
$(1_H)^G$ for some maximal subgroup $H$ of $G$. By Frobenius reciprocity this holds if and only if
the restriction of $\chi$ to $H$ contains the trivial character, i.e.
$\sum_{h \in H} \chi(h) \ne 0$.
-/
def IsPCharacter {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  haveI : ∀ H : Subgroup G, Fintype H := fun H => Fintype.ofFinite H
  ∃ H : Subgroup G, IsCoatom H ∧ ∑ h : H, χ h ≠ 0

/--
Let $G$ be a finite group, and $\chi$ an irreducible complex character of $G$. We call $\chi$ a
$P$-character if $\chi$ is a constituent of $(1_H)^G$ for some maximal subgroup $H$ of $G$; and
$\chi$ is said to be monomial if $\chi$ is induced by a linear character of a subgroup of $G$.
Conjecture: $G$ is solvable if and only if all its $P$-characters are monomial.

The necessity part of the conjecture is true (G. Qian, Y. Yang, Commun. Algebra, 46, no. 1
(2018), 167–175).
-/
@[category research open, AMS 20]
theorem kourovka_20_80 :
    ∀ (G : Type) (_ : Group G) (_ : Fintype G),
      Group.IsSolvable G ↔ ∀ χ ∈ Irr G, IsPCharacter χ → IsMonomial χ := by
  sorry

/-- Inducing the trivial character of $G$ itself gives the trivial character. -/
@[category test, AMS 20]
theorem inducedClassFunction_top_trivial (G : Type*) [Group G] [Fintype G] [Nonempty G] :
    inducedClassFunction (⊤ : Subgroup G) (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext g
  have hcard : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hG : (Nat.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  simp only [inducedClassFunction, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    dite_eq_left (Subgroup.mem_top _)]
  rw [hcard, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ hG]

end Kourovka.«20.80»
