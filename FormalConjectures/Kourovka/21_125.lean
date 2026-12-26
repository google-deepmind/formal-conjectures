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
# Conjecture 21.125

by I. Soroko (M. Bridson)

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.125.

- [HW08] F. Haglund and D. T. Wise, *Special cube complexes*, Geom. Funct. Anal. 17 (2008),
  1551--1620.
-/

@[expose] public section

namespace Kourovka.«21.125»

/-- The reduced word length $|g|$ of an element $g$ in the free group $F_m$ with respect to
its standard free basis. -/
def wordLength {m : ℕ} (g : FreeGroup (Fin m)) : ℕ :=
  (FreeGroup.toWord g).length

/-- An automorphism $\phi \in \mathrm{Aut}(F_m)$ has *polynomial growth of maximal degree
$m - 1$* if $\max_i |\phi^n(x_i)|$ grows at the rate $\Theta(n^{m-1})$ as $n \to \infty$. -/
def HasMaximalPolyGrowth (m : ℕ) (φ : MulAut (FreeGroup (Fin m))) : Prop :=
  ∃ (c₁ c₂ : ℝ) (N : ℕ),
    0 < c₁ ∧ 0 < c₂ ∧
    ∀ n : ℕ, N ≤ n →
      let L : ℝ := ((Finset.univ : Finset (Fin m)).sup
        (fun i => wordLength ((φ ^ n) (FreeGroup.of i))) : ℕ)
      c₁ * (n : ℝ) ^ (m - 1) ≤ L ∧ L ≤ c₂ * (n : ℝ) ^ (m - 1)

/-- The homomorphism $\mathbb{Z} \to \mathrm{Aut}(F_m)$ sending $k \mapsto \phi^k$,
used to form the free-by-cyclic semidirect product $F_m \rtimes_\phi \mathbb{Z}$. -/
def zpowAutHom {m : ℕ} (φ : MulAut (FreeGroup (Fin m))) :
    Multiplicative ℤ →* MulAut (FreeGroup (Fin m)) where
  toFun k := φ ^ (Multiplicative.toAdd k)
  map_one' := by simp
  map_mul' a b := by
    simp [toAdd_mul, zpow_add]

/-- The free-by-cyclic group $F_m \rtimes_\phi \mathbb{Z}$. -/
abbrev FreeByCyclic (m : ℕ) (φ : MulAut (FreeGroup (Fin m))) : Type :=
  SemidirectProduct (FreeGroup (Fin m)) (Multiplicative ℤ) (zpowAutHom φ)

/-- The Hydra group $G_m = \langle a_1, \dots, a_m, t \mid t^{-1} a_1 t = a_1,\;
t^{-1} a_i t = a_i a_{i-1} \text{ for all } i > 1 \rangle$. -/
abbrev HydraGroup (m : ℕ) : Type :=
  PresentedGroup
    { w : FreeGroup (Fin m ⊕ Unit) |
        let t : FreeGroup (Fin m ⊕ Unit) := FreeGroup.of (Sum.inr ())
        let a : Fin m → FreeGroup (Fin m ⊕ Unit) := fun i => FreeGroup.of (Sum.inl i)
        (∃ h0 : 0 < m, w = t⁻¹ * a ⟨0, h0⟩ * t * (a ⟨0, h0⟩)⁻¹) ∨
        (∃ (i : ℕ) (hi : i + 1 < m),
          w = t⁻¹ * a ⟨i + 1, hi⟩ * t * (a ⟨i + 1, hi⟩ * a ⟨i, Nat.lt_of_succ_lt hi⟩)⁻¹) }

/-- The right-angled Artin group $A(\Gamma)$ associated with a finite simple graph $\Gamma$
on vertex set $\mathrm{Fin}\,k$. -/
abbrev RAAG (k : ℕ) (Γ : SimpleGraph (Fin k)) : Type :=
  PresentedGroup
    { w : FreeGroup (Fin k) |
        ∃ u v : Fin k, Γ.Adj u v ∧
          w = FreeGroup.of u * FreeGroup.of v *
            (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ }

/-- A subgroup $H$ of $A$ is a *virtual retract* if there is a finite-index subgroup
$K \le A$ containing $H$ and a retraction $r : K \to H$ restricting to the identity on $H$. -/
def IsVirtualRetract {A : Type} [Group A] (H : Subgroup A) : Prop :=
  ∃ (K : Subgroup A) (hHK : H ≤ K), K.FiniteIndex ∧
    ∃ r : K →* H, ∀ h : H, r ⟨h.val, hHK h.prop⟩ = h

/-- A finitely generated group $G$ is *virtually special* (in the sense of Haglund--Wise) if
it has a finite-index subgroup isomorphic to a virtual-retract (convex-cocompact) subgroup
of a finitely generated right-angled Artin group $A(\Gamma)$. -/
def IsVirtuallySpecial (G : Type) [Group G] : Prop :=
  ∃ (H : Subgroup G), H.FiniteIndex ∧
    ∃ (k : ℕ) (Γ : SimpleGraph (Fin k)) (L : Subgroup (RAAG k Γ)),
      IsVirtualRetract L ∧ Nonempty (H ≃* L)

/--
Let $F_m$ be a free group of rank $m \ge 1$ and let $\phi \in \mathrm{Aut}(F_m)$ be a
polynomially growing automorphism of maximal degree $m - 1$. Is the free-by-cyclic group
$F_m \rtimes_\phi \mathbb{Z}$ virtually special?
-/
@[category research open, AMS 20]
theorem kourovka_21_125_a :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (φ : MulAut (FreeGroup (Fin m))),
        HasMaximalPolyGrowth m φ →
          IsVirtuallySpecial (FreeByCyclic m φ) := by
  sorry

/--
In particular, are the Hydra groups
$G_m = \langle a_1, \dots, a_m, t \mid t^{-1} a_1 t = a_1,\;
t^{-1} a_i t = a_i a_{i-1} \text{ for all } i > 1 \rangle$
virtually special for all $m \ge 1$?
-/
@[category research open, AMS 20]
theorem kourovka_21_125_b :
    ∀ (m : ℕ), 1 ≤ m → IsVirtuallySpecial (HydraGroup m) := by
  sorry

end Kourovka.«21.125»
