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
# Conjecture 8.9

by R. I. Grigorchuk

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 8.9.
- [Ch80] C. Chou, *Elementary amenable groups*, Illinois J. Math. 24 (1980), 396--407.
  [doi:10.1215/ijm/1256047608](https://doi.org/10.1215/ijm/1256047608)
- [MM26] J. MacManus, L. Mineh, *Tiling in some nonpositively curved groups*, Trans. Amer. Math.
  Soc. (2026). [doi:10.1090/tran/9763](https://doi.org/10.1090/tran/9763),
  [arXiv:2401.09545](https://arxiv.org/abs/2401.09545)
-/

@[expose] public section

namespace Kourovka.«8.9»

/--
A group $G$ has *property $P$* if every finite subset $F$ of $G$ is contained in a finite set $S$
that tiles $G$: there is a set $X \subseteq G$ such that the translates $Sx$ with $x \in X$ are
pairwise disjoint and cover $G$. In other words, every element of $G$ is $sx$ for exactly one pair
$(s, x) \in S \times X$ [Ch80, Section 4]. Such groups are also called
*monotileable* (B. Weiss, see [MM26]).

The inclusion $F \subseteq S$ is not strict: otherwise no finite group would have property $P$.
-/
def HasPropertyP (G : Type*) [Group G] : Prop :=
  ∀ F : Set G, F.Finite → ∃ S ⊇ F, S.Finite ∧ ∃ X, Subgroup.IsComplement S X

/--
(C. Chou). We say that a group $G$ has property $P$ if for every finite subset $F$ of $G$, there is
a finite subset $S \supset F$ and a subset $X \subset G$ such that $x_1S \cap x_2S$ is empty for any
$x_1, x_2 \in X$, $x_1 \neq x_2$, and $G = \bigcup_{x \in X} Sx$. Does every group have property
$P$?

The Notebook prints $x_1S \cap x_2S$ in the first condition. This is a misprint for
$Sx_1 \cap Sx_2$: Chou's definition uses the translates $Sx$ in both conditions [Ch80, p. 397].

The answer is positive for elementary amenable groups [Ch80, Proposition 4.2] and for acylindrically
hyperbolic groups [MM26, Theorem A]. The question is open even for amenable groups [MM26].
-/
@[category research open, question, AMS 5 20]
theorem kourovka_8_9 : ∀ (G : Type) [Group G], HasPropertyP G := by
  sorry

/--
Every residually finite group has property $P$. This is a special case of [Ch80, Corollary 4.7].

Proof: given a finite set $F$, take a subgroup $N$ of finite index such that the points of $F$ lie in
distinct left cosets of $N$. Extend $F$ to a set $S$ of representatives of all left cosets of $N$.
Then the translates $Sx$ with $x \in N$ tile $G$.
-/
@[category research solved, AMS 5 20]
theorem kourovka_8_9.variants.residually_finite (G : Type*) [Group G] [Group.ResiduallyFinite G] :
    HasPropertyP G := by
  intro F hF
  -- Take a subgroup $N$ of finite index such that $F$ meets each left coset $gN$ at most once.
  obtain ⟨N, _, hN⟩ : ∃ N : Subgroup G, N.FiniteIndex ∧ F.InjOn ((↑) : G → G ⧸ N) := by
    have : Nonempty (FiniteIndexNormalSubgroup G) := ⟨.ofSubgroup ⊤⟩
    choose! K hK using fun g : G ↦ Group.exists_finiteIndexNormalSubgroup_notMem g
    have := (hF.prod hF).to_subtype
    refine ⟨⨅ p : F ×ˢ F, (K (p.1.1⁻¹ * p.1.2)).toSubgroup,
      Subgroup.finiteIndex_iInf fun _ ↦ inferInstance, fun a ha b hb hab ↦ ?_⟩
    by_contra h
    exact hK (a⁻¹ * b) (by simpa [inv_mul_eq_one] using h) <|
      Subgroup.mem_iInf.1 (QuotientGroup.eq.1 hab) ⟨(a, b), ha, hb⟩
  -- Extend $F$ to a set $S$ of representatives of all left cosets of $N$.
  obtain ⟨S, hFS, hS⟩ := hN.bijOn_image.exists_extend (Set.subset_univ _)
    QuotientGroup.mk_surjective.range_eq.ge
  have hSN : Subgroup.IsComplement S N :=
    Subgroup.isComplement_subgroup_right_iff_bijective.2
      ⟨hS.injOn.injective, Set.surjOn_iff_surjective.1 hS.surjOn⟩
  exact ⟨S, hFS, hSN.finite_left, N, hSN⟩

end Kourovka.«8.9»
