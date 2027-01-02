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
# Kourovka 18.54: Groups equal to the union of conjugates of a proper finite nonabelian simple subgroup

Can a group $G$ be equal to the union of all conjugates $\bigcup_{g \in G} g H g^{-1}$ of a
proper finite nonabelian simple subgroup $H < G$?

This problem was posed by G. Cutolo.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300) (Problem 18.54, 21st ed., 2026)
- [Kourovka Notebook website](https://kourovkanotebookorg.wordpress.com/)
-/

@[expose] public section

namespace Kourovka.«18.54»

/-- The union of all conjugates $\bigcup_{g \in G} g H g^{-1}$ of a subgroup $H \le G$. -/
def unionOfConjugates {G : Type*} [Group G] (H : Subgroup G) : Set G :=
  ⋃ g : G, (fun h => g * h * g⁻¹) '' (H : Set G)

/-- A subgroup $H$ covers $G$ by its conjugates if and only if every element of $G$ can be
conjugated into $H$. -/
@[category API, AMS 20]
lemma unionOfConjugates_eq_univ_iff {G : Type*} [Group G] (H : Subgroup G) :
    unionOfConjugates H = Set.univ ↔ ∀ x : G, ∃ g : G, g * x * g⁻¹ ∈ H := by
  simp only [unionOfConjugates, Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_image,
    SetLike.mem_coe]
  constructor
  · intro h x
    obtain ⟨g, y, hy, rfl⟩ := h x
    exact ⟨g⁻¹, by group; exact hy⟩
  · intro h x
    obtain ⟨g, hg⟩ := h x
    exact ⟨g⁻¹, g * x * g⁻¹, hg, by group⟩

/-- Can a group $G$ be equal to the union of all conjugates $\bigcup_{g \in G} g H g^{-1}$ of a
proper finite nonabelian simple subgroup $H < G$?

The unrefereed preprint arXiv:2612.16894 claims an affirmative answer: for infinitely many
primes $q$ there is a countably infinite simple group that is the union of the conjugates of a
proper subgroup isomorphic to $\operatorname{PSL}_2(q)$ ([I. S. N. Mongo, *Centralizers in
locally finite simple groups and coverings by finite simple subgroups*, arXiv:2612.16894,
Theorem 7.1](https://arxiv.org/abs/2612.16894)). Kourovka Notebook v52 (Dec 14, 2026) still
lists Problem 18.54 as open. -/
@[category research open, question, AMS 20]
theorem kourovka_18_54 :
    ∃ (G : Type) (_ : Group G) (H : Subgroup G),
        H < ⊤ ∧ Finite H ∧ IsSimpleGroup H ∧ (¬ ∀ a b : H, a * b = b * a) ∧
        unionOfConjugates H = Set.univ := by
  sorry

/-- The full subgroup `⊤` trivially equals the union of its conjugates. -/
@[category test, AMS 20]
theorem unionOfConjugates_top (G : Type*) [Group G] :
    unionOfConjugates (⊤ : Subgroup G) = Set.univ := by
  rw [unionOfConjugates_eq_univ_iff]
  intro x
  exact ⟨1, trivial⟩

/-- For any nontrivial group, the trivial subgroup `⊥` does not cover the group by conjugates. -/
@[category test, AMS 20]
theorem unionOfConjugates_bot_ne_univ {G : Type*} [Group G] [Nontrivial G] :
    unionOfConjugates (⊥ : Subgroup G) ≠ Set.univ := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨g, hg⟩ := (unionOfConjugates_eq_univ_iff (⊥ : Subgroup G)).mp h x
  rw [Subgroup.mem_bot] at hg
  have hx1 : x = 1 := by
    calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [hg]
      _ = 1 := by group
  exact hx hx1

/-- A proper subgroup of an abelian group cannot cover the group by its conjugates. -/
@[category test, AMS 20]
theorem unionOfConjugates_ne_univ_of_comm {G : Type*} [CommGroup G]
    {H : Subgroup G} (hH : H < ⊤) :
    unionOfConjugates H ≠ Set.univ := by
  intro h
  have hcov := (unionOfConjugates_eq_univ_iff H).mp h
  apply hH.ne
  ext x
  simp only [Subgroup.mem_top, iff_true]
  obtain ⟨g, hg⟩ := hcov x
  have hx : g * x * g⁻¹ = x := by
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  rwa [hx] at hg

/-- The stabilizer of `2` in `Equiv.Perm (Fin 3)`. -/
def fixTwo : Subgroup (Equiv.Perm (Fin 3)) :=
  MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)

/-- The stabilizer of `2` in $S_3$ is proper and does not cover $S_3$ by its conjugates. -/
@[category test, AMS 20]
theorem unionOfConjugates_fixTwo_ne_univ :
    fixTwo < ⊤ ∧ unionOfConjugates fixTwo ≠ Set.univ := by
  constructor
  · rw [lt_top_iff_ne_top]
    intro h
    have hmem : Equiv.swap (0 : Fin 3) 2 ∈ fixTwo := h ▸ Subgroup.mem_top _
    change (Equiv.swap (0 : Fin 3) 2) • (2 : Fin 3) = 2 at hmem
    revert hmem
    decide
  · intro h
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    obtain ⟨g, hg⟩ := (unionOfConjugates_eq_univ_iff fixTwo).mp h c
    have hfix : c • (g⁻¹ • (2 : Fin 3)) = g⁻¹ • (2 : Fin 3) := by
      have hg' : (g * c * g⁻¹) • (2 : Fin 3) = 2 := hg
      have h1 : (g⁻¹ * (g * c * g⁻¹)) • (2 : Fin 3) = g⁻¹ • (2 : Fin 3) := by
        rw [mul_smul, hg']
      have h2 : g⁻¹ * (g * c * g⁻¹) = c * g⁻¹ := by group
      rwa [h2, mul_smul] at h1
    have hc : ∀ i : Fin 3, c • i ≠ i := by decide
    exact hc (g⁻¹ • 2) hfix

end Kourovka.«18.54»
