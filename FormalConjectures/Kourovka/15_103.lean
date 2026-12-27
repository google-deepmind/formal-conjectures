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
# Linearity of $\operatorname{Out}(F_3)$

Kourovka Notebook Problem 15.103 asks whether the outer automorphism group of a free group of
rank $3$ is linear. A group is linear if it admits a faithful finite-dimensional representation
over some field, equivalently if it embeds in $\operatorname{GL}_n(K)$ for some field $K$ and some
$n$.

Nielsen identified $\operatorname{Out}(F_2)$ with $\operatorname{GL}_2(\mathbb{Z})$, so
$\operatorname{Out}(F_2)$ is linear. Formanek and Procesi proved that $\operatorname{Aut}(F_n)$ is
not linear for $n \ge 3$. Since $\operatorname{Aut}(F_{n-1})$ embeds in $\operatorname{Out}(F_n)$,
$\operatorname{Out}(F_n)$ is not linear for $n \ge 4$. The remaining case $n = 3$ is the question
below. McCool constructed a faithful polynomial representation of $\operatorname{Out}(F_3)$.
Kielak proved that every linear representation of $\operatorname{Out}(F_3)$ of dimension at most
$6$, over a field of characteristic other than $2$ or $3$, factors through the natural map to
$\operatorname{GL}_3(\mathbb{Z})$.

*References:*
- [Kou] E. I. Khukhro and V. D. Mazurov, eds., *The Kourovka Notebook*, 21st ed., 2026.
  arXiv:1401.0300v52. Problem 15.103.
- [Nie24] J. Nielsen, *Die Isomorphismengruppe der freien Gruppen*, Math. Ann. **91** (1924),
  169–209.
- [FP92] E. Formanek and C. Procesi, *The automorphism group of a free group is not linear*,
  J. Algebra **149** (1992), 494–499.
- [McC89] J. McCool, *A faithful polynomial representation of $\operatorname{Out} F_3$*,
  Math. Proc. Cambridge Philos. Soc. **106** (1989), 207–213.
- [Kie15] D. Kielak, *Low-dimensional free and linear representations of $\operatorname{Out}(F_3)$*,
  J. Group Theory **18** (2015), 913–949. arXiv:1202.0923.
-/

@[expose] public section

namespace OutF3Linear

/-- The free group of rank $3$. -/
abbrev FreeRankThree := FreeGroup (Fin 3)

/-- The subgroup $\operatorname{Inn}(G)$ of inner automorphisms of $G$. -/
def Inn (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj (G := G)).range

/-- Conjugation in $\operatorname{Aut}(G)$ sends an inner automorphism to an inner automorphism. -/
instance inn_normal (G : Type*) [Group G] : (Inn G).Normal where
  conj_mem φ hφ ψ := by
    obtain ⟨g, rfl⟩ := hφ
    refine ⟨ψ g, ?_⟩
    ext x
    simp [MulAut.conj_apply, mul_assoc]

/-- The outer automorphism group $\operatorname{Out}(G) = \operatorname{Aut}(G)/\operatorname{Inn}(G)$. -/
abbrev Out (G : Type*) [Group G] :=
  MulAut G ⧸ Inn G

/-- $\operatorname{Out}(F_3)$. -/
abbrev OutF3 := Out FreeRankThree

/--
A group is linear if it admits an injective homomorphism into $\operatorname{GL}_n(K)$ for some
field $K$ and some natural number $n$.
-/
def IsLinearGroup (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (n : ℕ),
    ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin n) K, Function.Injective ρ

/-- Every inner automorphism lies in $\operatorname{Inn}(G)$. -/
@[category test, AMS 20]
theorem conj_mem_inn (G : Type*) [Group G] (g : G) : MulAut.conj g ∈ Inn G :=
  ⟨g, rfl⟩

/-- A commutative group has trivial inner automorphism group. -/
@[category test, AMS 20]
theorem inn_eq_bot_of_commGroup (G : Type*) [CommGroup G] : Inn G = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro φ hφ
  obtain ⟨g, rfl⟩ := hφ
  ext x
  simp [MulAut.conj_apply]

/-- The general linear group $\operatorname{GL}_n(K)$ is linear. -/
@[category test, AMS 20]
theorem isLinearGroup_generalLinearGroup (K : Type) [Field K] (n : ℕ) :
    IsLinearGroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  ⟨K, inferInstance, n, MonoidHom.id _, fun _ _ h => h⟩

/-- The first two generators of $F_3$ do not commute. -/
@[category test, AMS 20]
theorem freeRankThree_generators_not_commute :
    FreeGroup.of (0 : Fin 3) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0 := by
  intro h
  let ρ : FreeRankThree →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i : Fin 3 =>
      if i = 0 then Equiv.swap 0 1 else if i = 1 then Equiv.swap 1 2 else 1
  have hρ := congrArg ρ h
  simp [ρ] at hρ
  exact absurd hρ (by decide)

/-- The class of an automorphism in $\operatorname{Out}(G)$ is trivial if and only if the
automorphism is inner. -/
@[category test, AMS 20]
theorem out_mk_eq_one_iff (G : Type*) [Group G] (φ : MulAut G) :
    (φ : Out G) = 1 ↔ φ ∈ Inn G :=
  QuotientGroup.eq_one_iff φ

/--
Kourovka Notebook Problem 15.103. Is the group $\operatorname{Out}(F_3)$ of outer automorphisms
of a free group of rank $3$ linear?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_103 : IsLinearGroup OutF3 := by
  sorry

end OutF3Linear
