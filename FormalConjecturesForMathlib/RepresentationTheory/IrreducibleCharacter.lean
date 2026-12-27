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

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Character
public import FormalConjecturesUtil.Attributes.Basic
public meta import FormalConjecturesUtil.Attributes.AMS
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace IrreducibleCharacter

/-!
# Irreducible complex characters and induced class functions

* `Irr G`: the irreducible complex characters of `G`, viewed as functions `G → ℂ`.
* `SameDegrees G H`: the irreducible complex characters of `G` and `H` have the same degrees,
  with multiplicities.
* `inducedClassFunction H lam`: the class function on `G` induced from a function `lam` on a
  subgroup `H`.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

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
The character of $G$ induced from a function $\lambda$ on a subgroup $H \leqslant G$:
$$\lambda^G(g) = \frac{1}{|H|} \sum_{x \in G,\ x^{-1} g x \in H} \lambda(x^{-1} g x).$$
-/
noncomputable def inducedClassFunction {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    (lam : H → ℂ) (g : G) : ℂ :=
  haveI := Classical.decPred (· ∈ H)
  (Nat.card H : ℂ)⁻¹ *
    ∑ x : G, if hx : x⁻¹ * g * x ∈ H then lam ⟨x⁻¹ * g * x, hx⟩ else 0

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

end IrreducibleCharacter
