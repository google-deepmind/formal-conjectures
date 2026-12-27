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
# Linearity of free-by-cyclic groups

Kourovka Notebook Problem 19.16 asks whether every free-by-cyclic group of the form
$F_n \rtimes \mathbb{Z}$ is linear. The question was posed by C. Druţu and M. Sapir and recorded
by J. O. Button. A group is linear if it embeds in $\operatorname{GL}_d(K)$ for some field $K$
and some dimension $d$.

Hyperbolic free-by-cyclic groups are linear, because they are virtually special. Button showed
that some free-by-cyclic groups, including Gersten's group, are not linear over any field of
positive characteristic. Wise proved in 2026 that Gersten's group is linear in characteristic
zero; the embedding in Wise, *Linearity of tubular groups*, §3, gives linearity over
$\mathbb{Q}(u)$ for that particular group. Kudlińska and Valiunas, Mathematische Annalen 2025, still call the linearity of all
free-by-cyclic groups an important open question. The December 2026 Kourovka Notebook lists
Problem 19.16 with no solution comment.

*References:*
- D. T. Wise, *Linearity of tubular groups*, 2026. arXiv:2610.12590, §3.
- [DS04] C. Druţu and M. Sapir, *Non-linear residually finite groups*, 2004.
  arXiv:math/0405470.
- [But17] J. O. Button, *Free by cyclic groups and linear groups with restricted unipotent
  elements*, Groups Complex. Cryptol. 9 (2017).
- [KV25] M. Kudlińska and M. Valiunas, *Free-by-cyclic groups are equationally Noetherian*,
  Math. Ann. (2025). arXiv:2407.08809.
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 19.16.
-/

@[expose] public section

namespace FreeByCyclicLinear

/-- The free group $F_n$ of rank $n$. -/
abbrev FreeRank (n : ℕ) := FreeGroup (Fin n)

/--
The free-by-cyclic group $F_n \rtimes_\varphi \mathbb{Z}$ attached to an action of
$\mathbb{Z}$ on $F_n$.
-/
abbrev FreeByCyclic (n : ℕ) (φ : Multiplicative ℤ →* MulAut (FreeRank n)) :=
  SemidirectProduct (FreeRank n) (Multiplicative ℤ) φ

/--
A group is linear if it admits an injective homomorphism into $\operatorname{GL}_d(K)$ for some
field $K$ and some natural number $d$.
-/
def IsLinearGroup (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (d : ℕ),
    ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin d) K, Function.Injective ρ

/-- Every general linear group is linear. -/
@[category test, AMS 20]
theorem isLinearGroup_generalLinearGroup (K : Type) [Field K] (d : ℕ) :
    IsLinearGroup (Matrix.GeneralLinearGroup (Fin d) K) :=
  ⟨K, inferInstance, d, MonoidHom.id _, fun _ _ h => h⟩

/-- The free factor embeds in the free-by-cyclic group. -/
@[category test, AMS 20]
theorem inl_injective_freeByCyclic (n : ℕ)
    (φ : Multiplicative ℤ →* MulAut (FreeRank n)) :
    Function.Injective (SemidirectProduct.inl : FreeRank n →* FreeByCyclic n φ) :=
  SemidirectProduct.inl_injective

/-- The cyclic factor embeds in the free-by-cyclic group. -/
@[category test, AMS 20]
theorem inr_injective_freeByCyclic (n : ℕ)
    (φ : Multiplicative ℤ →* MulAut (FreeRank n)) :
    Function.Injective (SemidirectProduct.inr : Multiplicative ℤ →* FreeByCyclic n φ) :=
  SemidirectProduct.inr_injective

/-- The free factor lies in the kernel of the projection onto the cyclic factor. -/
@[category test, AMS 20]
theorem rightHom_inl_freeByCyclic (n : ℕ)
    (φ : Multiplicative ℤ →* MulAut (FreeRank n)) (g : FreeRank n) :
    SemidirectProduct.rightHom (SemidirectProduct.inl g : FreeByCyclic n φ) = 1 :=
  SemidirectProduct.rightHom_inl g

/-- The first two generators of $F_2$ do not commute. -/
@[category test, AMS 20]
theorem freeRankTwo_generators_not_commute :
    FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0 := by
  intro h
  let ρ : FreeRank 2 →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i : Fin 2 =>
      if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hρ := congrArg ρ h
  simp [ρ] at hρ
  exact absurd hρ (by decide)

/--
Kourovka Notebook Problem 19.16. Is every free-by-cyclic group of the form
$F_n \rtimes \mathbb{Z}$ linear?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_16 :
    ∀ (n : ℕ) (φ : Multiplicative ℤ →* MulAut (FreeRank n)),
      IsLinearGroup (FreeByCyclic n φ) := by
  sorry

end FreeByCyclicLinear
