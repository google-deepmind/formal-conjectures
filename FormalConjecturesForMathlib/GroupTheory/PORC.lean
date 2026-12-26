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

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.Ext

@[expose] public section

/-!
# Counting finite groups up to isomorphism and PORC functions

This file defines the number `numGroupsOfOrder m` of isomorphism classes of groups of order `m`,
and the predicate `IsPORCOnPrimes` for functions that are polynomial on residue classes on the
primes.
-/

/--
Isomorphism of group structures on `Fin m`.
-/
def groupIsoSetoid (m : ℕ) : Setoid (Group (Fin m)) where
  r g₁ g₂ := Nonempty (@MulEquiv (Fin m) (Fin m) g₁.toMul g₂.toMul)
  iseqv :=
    { refl := fun g => ⟨@MulEquiv.refl (Fin m) g.toMul⟩
      symm := fun {g₁ g₂} ⟨e⟩ => ⟨@MulEquiv.symm (Fin m) (Fin m) g₁.toMul g₂.toMul e⟩
      trans := fun {g₁ g₂ g₃} ⟨e₁⟩ ⟨e₂⟩ =>
        ⟨@MulEquiv.trans (Fin m) (Fin m) (Fin m) g₁.toMul g₂.toMul g₃.toMul e₁ e₂⟩ }

/--
The number of isomorphism classes of groups of order `m`.
-/
noncomputable def numGroupsOfOrder (m : ℕ) : ℕ :=
  Nat.card (Quotient (groupIsoSetoid m))

/--
A function `f : ℕ → ℕ` is **PORC** (polynomial on residue classes) on primes if there exist a
positive modulus `N` and rational polynomials `g : Fin N → Polynomial ℚ` such that
`(f p : ℚ) = (g ⟨p % N, _⟩).eval (p : ℚ)` for every prime `p`.
-/
def IsPORCOnPrimes (f : ℕ → ℕ) : Prop :=
  ∃ (N : ℕ) (hN : 0 < N) (g : Fin N → Polynomial ℚ),
    ∀ p : ℕ, p.Prime → (f p : ℚ) = (g ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)

/--
There are only finitely many group structures on `Fin m`.
-/
lemma finite_group_fin (m : ℕ) : Finite (Group (Fin m)) := by
  refine Finite.of_injective (fun g : Group (Fin m) => g.mul) ?_
  intro g₁ g₂ h
  exact @Group.ext (Fin m) g₁ g₂ h

/--
There is a unique group of order $1$ up to isomorphism.
-/
theorem numGroupsOfOrder_one : numGroupsOfOrder 1 = 1 := by
  let g₀ : Group (Fin 1) :=
    (Equiv.ofUnique (Fin 1) (Multiplicative (ZMod 1))).group
  have : Subsingleton (Quotient (groupIsoSetoid 1)) := by
    refine ⟨fun q₁ q₂ => ?_⟩
    induction q₁, q₂ using Quotient.ind₂ with
    | _ g₁ g₂ =>
      apply Quotient.sound
      exact ⟨@MulEquiv.mk (Fin 1) (Fin 1) g₁.toMul g₂.toMul (Equiv.refl (Fin 1))
        (fun _ _ => Subsingleton.elim _ _)⟩
  have : Nonempty (Quotient (groupIsoSetoid 1)) := ⟨Quotient.mk (groupIsoSetoid 1) g₀⟩
  exact Nat.card_unique

/--
For every prime $p$, there is a unique group of order $p$ up to isomorphism.
-/
theorem numGroupsOfOrder_prime {p : ℕ} (hp : p.Prime) : numGroupsOfOrder p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by
    simp [ZMod.card]
  let e₀ : Fin p ≃ Multiplicative (ZMod p) := (Fintype.equivFinOfCardEq hcard).symm
  let g₀ : Group (Fin p) := e₀.group
  have : Subsingleton (Quotient (groupIsoSetoid p)) := by
    refine ⟨fun q₁ q₂ => ?_⟩
    induction q₁, q₂ using Quotient.ind₂ with
    | _ g₁ g₂ =>
      apply Quotient.sound
      have hc₁ := @isCyclic_of_prime_card (Fin p) g₁ p ⟨hp⟩ (Nat.card_fin p)
      have hc₂ := @isCyclic_of_prime_card (Fin p) g₂ p ⟨hp⟩ (Nat.card_fin p)
      exact ⟨@mulEquivOfCyclicCardEq (Fin p) (Fin p) g₁ g₂ hc₁ hc₂ rfl⟩
  have : Nonempty (Quotient (groupIsoSetoid p)) := ⟨Quotient.mk (groupIsoSetoid p) g₀⟩
  exact Nat.card_unique

/--
There are at least two non-isomorphic groups of order $4$ (the cyclic group
$\mathbb{Z}/4\mathbb{Z}$ and the Klein four-group $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$).
-/
theorem two_le_numGroupsOfOrder_four : 2 ≤ numGroupsOfOrder 4 := by
  have : Finite (Group (Fin 4)) := finite_group_fin 4
  have : Finite (Quotient (groupIsoSetoid 4)) := Quotient.finite _
  have hcard₁ : Fintype.card (Multiplicative (ZMod 4)) = 4 := by simp
  have hcard₂ : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by simp
  let e₁ : Fin 4 ≃ Multiplicative (ZMod 4) := (Fintype.equivFinOfCardEq hcard₁).symm
  let e₂ : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) := (Fintype.equivFinOfCardEq hcard₂).symm
  have hne : Quotient.mk (groupIsoSetoid 4) e₁.group ≠ Quotient.mk (groupIsoSetoid 4) e₂.group := by
    intro hq
    obtain ⟨φ⟩ := Quotient.exact hq
    let ψ₁ := @MulEquiv.symm (Fin 4) (Multiplicative (ZMod 4)) e₁.group.toMul _
      (e₁.mulEquiv)
    let ψ₂ := @MulEquiv.trans (Multiplicative (ZMod 4)) (Fin 4) (Fin 4) _ e₁.group.toMul
      e₂.group.toMul ψ₁ φ
    let ψ : Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
      @MulEquiv.trans (Multiplicative (ZMod 4)) (Fin 4) (Multiplicative (ZMod 2 × ZMod 2))
        _ e₂.group.toMul _ ψ₂ (e₂.mulEquiv)
    let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
    have hx : x * x ≠ 1 := by
      intro h
      have h' : (1 : ZMod 4) + 1 = 0 := congrArg Multiplicative.toAdd h
      exact absurd h' (by decide)
    have hsq : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y * y = 1 := by
      intro y
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd y + Multiplicative.toAdd y = (0, 0)
      ext <;> exact CharTwo.add_self_eq_zero _
    have hmap : ψ (x * x) = ψ 1 := by
      rw [map_mul, map_one, hsq]
    exact hx (ψ.injective hmap)
  let _ : Fintype (Quotient (groupIsoSetoid 4)) := Fintype.ofFinite _
  have hlt : 1 < Nat.card (Quotient (groupIsoSetoid 4)) := by
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨Quotient.mk (groupIsoSetoid 4) e₁.group, Quotient.mk (groupIsoSetoid 4) e₂.group, hne⟩
  exact hlt
