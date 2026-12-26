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
# Conjecture 20.78

by G. Qian

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.78.

For an irreducible complex character $\chi$ of a finite group $G$, the codegree of $\chi$ is
$\operatorname{cod}(\chi) = |G : \ker \chi| / \chi(1)$.
-/

@[expose] public section

namespace Kourovka.«20.78»

open CategoryTheory

/--
The codegree $\operatorname{cod}(\chi) = |G : \ker \chi| / \chi(1)$ of the character of a
finite-dimensional complex representation $V$ of $G$. Here $\ker \chi$ is the kernel of the
representation, and $\chi(1)$ is the dimension of $V$.
-/
noncomputable def codegree {G : Type} [Group G] (V : FDRep ℂ G) : ℕ :=
  V.ρ.ker.index / Module.finrank ℂ V

/--
The set $\operatorname{Cod}(G)$ of codegrees of the irreducible complex characters of $G$.
An irreducible character is the character of a simple object of `FDRep ℂ G`.
-/
noncomputable def Cod (G : Type) [Group G] : Set ℕ :=
  {n | ∃ V : FDRep ℂ G, Simple V ∧ codegree V = n}

/--
The trivial one-dimensional complex representation of $G$.
-/
noncomputable def trivRep (G : Type) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

@[category API, AMS 20]
lemma trivRep_ρ (G : Type) [Group G] (g : G) :
    ((forget₂ (FDRep ℂ G) (Rep.{0, 0, 0} ℂ G)).obj (trivRep G)).ρ g = 1 := rfl

/-- The endomorphisms of the trivial representation are exactly the linear endomorphisms of
$\mathbb{C}$. -/
@[category API, AMS 20]
noncomputable def trivRepEndEquiv (G : Type) [Group G] :
    (trivRep G ⟶ trivRep G) ≃ₗ[ℂ] (ℂ →ₗ[ℂ] ℂ) :=
  (FDRep.forget₂HomLinearEquiv _ _).symm ≪≫ₗ Rep.homLinearEquiv _ _ ≪≫ₗ
  { toFun := fun f => f.toLinearMap
    invFun := fun f => ⟨f, fun g => by
      rw [trivRep_ρ]
      ext
      simp
      rfl⟩
    left_inv := fun f => rfl
    right_inv := fun f => rfl
    map_add' := fun f g => rfl
    map_smul' := fun c f => rfl }

/-- The trivial representation of a finite group is irreducible. -/
@[category test, AMS 20]
theorem simple_trivRep (G : Type) [Group G] [Finite G] : Simple (trivRep G) := by
  rw [FDRep.simple_iff_end_is_rank_one, (trivRepEndEquiv G).finrank_eq, Module.finrank_linearMap]
  simp

/-- The trivial representation has codegree $1$. -/
@[category test, AMS 20]
theorem codegree_trivRep (G : Type) [Group G] : codegree (trivRep G) = 1 := by
  have hker : (trivRep G).ρ.ker = ⊤ := by
    ext g
    simp [MonoidHom.mem_ker]
    rfl
  have hdim : Module.finrank ℂ (trivRep G) = 1 := Module.finrank_self ℂ
  simp [codegree, hker, hdim]

/-- $1$ is a codegree of every finite group. -/
@[category test, AMS 20]
theorem one_mem_Cod (G : Type) [Group G] [Finite G] : 1 ∈ Cod G :=
  ⟨trivRep G, simple_trivRep G, codegree_trivRep G⟩

/--
For an irreducible complex character $\chi$ of a finite group $G$, the codegree of $\chi$ is
defined by $\operatorname{cod}(\chi) = |G : \ker \chi| / \chi(1)$. Let
$\operatorname{Cod}(G)$ be the set of irreducible character codegrees of $G$. Conjecture: if $G$
has an element of order $m$, then $m$ divides some member of $\operatorname{Cod}(G)$.

The conjecture is proved when $m$ is a prime power (G. Qian, Arch. Math., 97 (2011), 99–103);
when $m$ is square-free (I. M. Isaacs, Arch. Math., 97 (2011), 499–501); when $G$ is solvable
(G. Qian, Bull. London Math. Soc., 53 (2021) 820–824); when $G$ is a symmetric or alternating
group (E. Giannelli, J. Algebra Appl., 23, no. 9 (2024), article ID 2450144); when $G$ is an
almost simple group (S. Y. Madanha, Commun. Algebra, 51, no. 7 (2023), 3143–3151); and when
$F(G) = 1$ (Z. Akhlaghi, E. Pacifici, L. Sanus, J. Algebra, 644 (2024), 428–441).
-/
@[category research open, AMS 20]
theorem kourovka_20_78 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G) (g : G),
      ∃ n ∈ Cod G, orderOf g ∣ n := by
  sorry

end Kourovka.«20.78»
