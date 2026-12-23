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
# Malle's conjecture (weak form)

Let $G \le S_n$ be a transitive permutation group of degree $n \ge 2$. For each $g \in G$, the
*index* of $g$ is $\operatorname{ind}(g) = n - c(g)$, where $c(g)$ is the number of cycles
(including fixed points) of $g$ on ${1, \dots, n}$, and Malle's invariant is
$$a(G) = \min_{g \in G \setminus {1}} \operatorname{ind}(g).$$

Let $N(\mathbb{Q}, G; X)$ denote the number of isomorphism classes of degree-$n$ number fields
$K/\mathbb{Q}$ whose Galois closure $\widetilde{K}/\mathbb{Q}$ has Galois group permutation-isomorphic
to $G \le S_n$ and whose discriminant satisfies $|\operatorname{disc}(K)| \le X$.

The **weak form of Malle's conjecture** asserts that for every $\varepsilon > 0$ there exist
constants $c_1, c_2 > 0$ such that for all sufficiently large $X$,
$$c_1 X^{1/a(G)} \le N(\mathbb{Q}, G; X) \le c_2 X^{1/a(G) + \varepsilon}.$$

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Malle%27s_conjecture)
* [Ma02] G. Malle, *On the distribution of Galois groups*, J. Number Theory 92 (2002), 315–329.
* [Kl05] J. Klüners, *A counterexample to Malle's conjecture on the asymptotics of discriminants*,
  C. R. Math. Acad. Sci. Paris 340 (2005), 411–414 (disproves the strong form with exact
  $log X$ exponent, leaving the weak form open).
-/

@[expose] public section

open Filter

namespace MalleConjecture

/-- The index of a permutation $g \in S_n$, defined as $n - c(g)$ where $c(g)$ is the number of
orbits (cycles, including fixed points) of $\langle g \rangle$ acting on $\mathrm{Fin}, n$. -/
noncomputable def permIndex {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ :=
  n - Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (Fin n)))

/-- Malle's $a$-invariant of a subgroup $G \le S_n$: the minimum index of a non-identity element
of $G$. -/
noncomputable def malleA {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  sInf { k : ℕ | ∃ g ∈ G, g ≠ 1 ∧ permIndex g = k }

/-- Two intermediate fields of $\overline{\mathbb{Q}}/\mathbb{Q}$ are equivalent if they are
isomorphic as $\mathbb{Q}$-algebras. -/
def fieldIsoSetoid : Setoid (IntermediateField ℚ (AlgebraicClosure ℚ)) where
  r K₁ K₂ := Nonempty (K₁ ≃ₐ[ℚ] K₂)
  iseqv :=
    ⟨fun _ => ⟨AlgEquiv.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- A finite intermediate field $K \subseteq \overline{\mathbb{Q}}$ has Galois group permutation-isomorphic
to $G \le S_n$ if the Galois group of its normal closure $\widetilde{K}/\mathbb{Q}$, acting by
post-composition on the $\mathbb{Q}$-algebra embeddings $K \hookrightarrow \widetilde{K}$, is
permutation-isomorphic to $G$ acting on $\mathrm{Fin}, n$. -/
def HasGaloisGroup {n : ℕ} (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  ∃ (e : (K →ₐ[ℚ] L) ≃ Fin n) (ψ : (L ≃ₐ[ℚ] L) ≃* G),
    ∀ (σ : L ≃ₐ[ℚ] L) (φ : K →ₐ[ℚ] L),
      e ((σ : L →ₐ[ℚ] L).comp φ) = (ψ σ : Equiv.Perm (Fin n)) (e φ)

/-- The counting function $N(\mathbb{Q}, G; X)$: the number of $\mathbb{Q}$-isomorphism classes of
degree-$n$ number fields $K \subseteq \overline{\mathbb{Q}}$ with Galois group permutation-isomorphic
to $G \le S_n$ and $|\operatorname{disc}(K)| \le X$. -/
noncomputable def malleCount {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (X : ℝ) : ℕ :=
  Nat.card { c : Quotient fieldIsoSetoid |
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K),
      Quotient.mk fieldIsoSetoid K = c ∧
      Module.finrank ℚ K = n ∧
      HasGaloisGroup K G ∧
      |(NumberField.discr K : ℝ)| ≤ X }

/-- **Weak Malle's Conjecture** (Malle, 2002).
For every transitive subgroup $G \le S_n$ with $n \ge 2$ and every $\varepsilon > 0$, there exist
constants $c_1, c_2 > 0$ such that for all sufficiently large $X$,
$$c_1 X^{1/a(G)} \le N(\mathbb{Q}, G; X) \le c_2 X^{1/a(G) + \varepsilon}.$$ -/
@[category research open, AMS 11 12]
theorem weak_malle_conjecture {n : ℕ} (hn : 2 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive G (Fin n)] :
    ∀ ε : ℝ, 0 < ε →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ᶠ X : ℝ in atTop,
          c₁ * X ^ ((1 : ℝ) / (malleA G : ℝ)) ≤ (malleCount G X : ℝ) ∧
          (malleCount G X : ℝ) ≤ c₂ * X ^ ((1 : ℝ) / (malleA G : ℝ) + ε) := by
  sorry

/-- The identity permutation has index $0$. -/
@[category test, AMS 11 12]
theorem permIndex_one (n : ℕ) : permIndex (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold permIndex
  have hbij : Function.Bijective
      (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (1 : Equiv.Perm (Fin n))) (Fin n))) := by
    refine ⟨?_, Quotient.mk_surjective⟩
    intro x y hxy
    have horb : MulAction.orbitRel (Subgroup.zpowers (1 : Equiv.Perm (Fin n))) (Fin n) x y :=
      Quotient.exact hxy
    rcases horb with ⟨⟨g, hg⟩, rfl⟩
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hg
    subst hg
    rfl
  have hcard :
      Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (1 : Equiv.Perm (Fin n))) (Fin n))) = n := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]
  omega

/-- Every non-identity permutation has positive index. -/
@[category test, AMS 11 12]
theorem permIndex_pos_of_ne_one {n : ℕ} {g : Equiv.Perm (Fin n)} (hg : g ≠ 1) :
    0 < permIndex g := by
  unfold permIndex
  set s := MulAction.orbitRel (Subgroup.zpowers g) (Fin n)
  have hnot_inj : ¬ Function.Injective (Quotient.mk s) := by
    intro hinj
    apply hg
    refine Equiv.Perm.ext fun x => ?_
    apply hinj
    apply Quotient.sound
    exact ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩
  have : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  have hsurj : Function.Surjective (Quotient.mk s) := Quotient.mk_surjective
  have hlt : Nat.card (Quotient s) < n := by
    rw [Nat.card_eq_fintype_card]
    by_contra hge
    push Not at hge
    have hle : Fintype.card (Quotient s) ≤ n := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
    have hcard_eq : Fintype.card (Fin n) = Fintype.card (Quotient s) := by
      rw [Fintype.card_fin]
      exact (le_antisymm hle hge).symm
    exact hnot_inj ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcard_eq⟩).1
  omega

/-- Every transposition has index $1$. -/
@[category test, AMS 11 12]
theorem permIndex_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    permIndex (Equiv.swap i j) = 1 := by
  unfold permIndex
  set s := MulAction.orbitRel (Subgroup.zpowers (Equiv.swap i j)) (Fin n)
  have hmem : ∀ (g : Subgroup.zpowers (Equiv.swap i j)),
      (g : Equiv.Perm (Fin n)) = 1 ∨ (g : Equiv.Perm (Fin n)) = Equiv.swap i j := by
    rintro ⟨g, hg⟩
    rcases hg with ⟨k, rfl⟩
    dsimp only
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow, one_mul, zpow_one]
  let f : {x : Fin n // x ≠ j} → Quotient s := fun x => Quotient.mk s x.1
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rcases Quotient.exact hxy with ⟨g, hg⟩
      change (g : Equiv.Perm (Fin n)) y = x at hg
      apply Subtype.ext
      dsimp only
      rcases hmem g with h1 | h2
      · rw [h1] at hg
        exact hg.symm
      · rw [h2] at hg
        by_cases hyi : y = i
        · subst hyi
          rw [Equiv.swap_apply_left] at hg
          exact (hx hg.symm).elim
        · rw [Equiv.swap_apply_of_ne_of_ne hyi hy] at hg
          exact hg.symm
    · intro q
      rcases Quotient.exists_rep q with ⟨x, rfl⟩
      by_cases hxj : x = j
      · rw [hxj]
        refine ⟨⟨i, hij⟩, Quotient.sound ?_⟩
        exact ⟨⟨Equiv.swap i j, Subgroup.mem_zpowers _⟩, Equiv.swap_apply_right i j⟩
      · exact ⟨⟨x, hxj⟩, rfl⟩
  have hcard : Nat.card (Quotient s) = n - 1 := by
    rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hn : 1 ≤ n := by omega
  omega

/-- For every transitive subgroup $G \le S_n$ with $n \ge 2$, Malle's invariant satisfies
$1 \le a(G)$. -/
@[category test, AMS 11 12]
theorem one_le_malleA {n : ℕ} (hn : 2 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive G (Fin n)] :
    1 ≤ malleA G := by
  unfold malleA
  have hne : { k : ℕ | ∃ g ∈ G, g ≠ 1 ∧ permIndex g = k }.Nonempty := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    obtain ⟨⟨g, hg⟩, hact⟩ := MulAction.exists_smul_eq G i0 i1
    refine ⟨permIndex g, g, hg, ?_, rfl⟩
    intro h1
    have h01 : i0 = i1 := by simpa [h1] using hact
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  exact le_csInf hne (by
    rintro k ⟨g, -, hg, rfl⟩
    exact permIndex_pos_of_ne_one hg)

/-- For the full symmetric group $S_n$ ($n \ge 2$), Malle's invariant is $a(S_n) = 1$. -/
@[category test, AMS 11 12]
theorem malleA_top {n : ℕ} (hn : 2 ≤ n) :
    malleA (⊤ : Subgroup (Equiv.Perm (Fin n))) = 1 := by
  have : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin n))) (Fin n) :=
    ⟨fun x y => ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  have hge : 1 ≤ malleA (⊤ : Subgroup (Equiv.Perm (Fin n))) := one_le_malleA hn ⊤
  have hle : malleA (⊤ : Subgroup (Equiv.Perm (Fin n))) ≤ 1 := by
    unfold malleA
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    refine Nat.sInf_le ⟨Equiv.swap i0 i1, Subgroup.mem_top _, ?_, permIndex_swap h01⟩
    intro h1
    have := Equiv.Perm.congr_fun h1 i0
    simp at this
    exact h01 this.symm
  omega

end MalleConjecture
