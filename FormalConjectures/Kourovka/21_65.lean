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
# Problem 21.65

by E. I. Khukhro

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.65.

An affirmative answer to part (b) is known when $|\varphi|$ is a prime power
(B. Hartley--V. Turau), or when $(|G|, |\varphi|) = 1$ (A. Turull, B. Hartley--I. M. Isaacs).
See also Problem 19.43.
-/

@[expose] public section

namespace Kourovka.«21.65»

/--
The upper Fitting series of $G$: $F_0(G) = \{1\}$, and $F_{k+1}(G)$ is the largest normal
subgroup $N$ of $G$ containing $F_k(G)$ such that $N / F_k(G)$ is nilpotent, that is, such that
some term of the lower central series of $N$ is contained in $F_k(G)$.
-/
def fittingSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊥
  | k + 1 =>
    sSup {N : Subgroup G | N.Normal ∧ fittingSeries G k ≤ N ∧
      ∃ m : ℕ, N.lowerCentralSeries m ≤ fittingSeries G k}

/--
The Fitting height of a finite soluble group $G$: the least $k$ such that $F_k(G) = G$.
-/
noncomputable def fittingHeight (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | fittingSeries G k = ⊤}

/-- The fixed-point subgroup $C_G(\varphi)$ of an automorphism $\varphi$ of $G$. -/
def fixedPoints {G : Type*} [Group G] (φ : MulAut G) : Subgroup G where
  carrier := {g : G | φ g = g}
  mul_mem' := by
    intro x y hx hy
    change φ (x * y) = x * y
    rw [map_mul, show φ x = x from hx, show φ y = y from hy]
  one_mem' := by simp
  inv_mem' := by
    intro x hx
    change φ x⁻¹ = x⁻¹
    rw [map_inv, show φ x = x from hx]

/--
The Fitting height of a subgroup $H \leqslant G$, computed inside $H$.
-/
noncomputable def subgroupFittingHeight {G : Type*} [Group G] (H : Subgroup G) : ℕ :=
  fittingHeight H

/--
Suppose that $\varphi$ is an automorphism of a finite soluble group $G$. Must $G$ contain a
subgroup of index bounded in terms of $|\varphi|$ and $|C_G(\varphi)|$ whose Fitting height is
bounded in terms of $|\varphi|$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_65_a :
    ∃ (f : ℕ → ℕ) (i : ℕ → ℕ → ℕ),
      ∀ (G : Type) (_ : Group G) (_ : Finite G), Group.IsSolvable G →
        ∀ φ : MulAut G,
          ∃ H : Subgroup G,
            H.index ≤ i (orderOf φ) (Nat.card (fixedPoints φ)) ∧
              subgroupFittingHeight H ≤ f (orderOf φ) := by
  sorry

/--
Suppose that $\varphi$ is an automorphism of a finite soluble group $G$. Must $G$ contain a
subgroup of index bounded in terms of $|\varphi|$ and $|C_G(\varphi)|$ whose Fitting height is
bounded even in terms of the composition length of $\langle \varphi \rangle$?

The composition length of the cyclic group $\langle \varphi \rangle$ is the number of prime
factors of $|\varphi|$, counted with multiplicity.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_65_b :
    ∃ (f : ℕ → ℕ) (i : ℕ → ℕ → ℕ),
      ∀ (G : Type) (_ : Group G) (_ : Finite G), Group.IsSolvable G →
        ∀ φ : MulAut G,
          ∃ H : Subgroup G,
            H.index ≤ i (orderOf φ) (Nat.card (fixedPoints φ)) ∧
              subgroupFittingHeight H ≤ f (orderOf φ).primeFactorsList.length := by
  sorry

/-- The Fitting series starts at the trivial subgroup. -/
@[category test, AMS 20]
theorem fittingSeries_zero (G : Type*) [Group G] : fittingSeries G 0 = ⊥ := rfl

/-- The identity element is fixed by every automorphism. -/
@[category test, AMS 20]
theorem one_mem_fixedPoints {G : Type*} [Group G] (φ : MulAut G) : (1 : G) ∈ fixedPoints φ :=
  (fixedPoints φ).one_mem

/-- The identity automorphism fixes every element. -/
@[category test, AMS 20]
theorem fixedPoints_one (G : Type*) [Group G] : fixedPoints (1 : MulAut G) = ⊤ := by
  ext g
  simp [fixedPoints]

end Kourovka.«21.65»
