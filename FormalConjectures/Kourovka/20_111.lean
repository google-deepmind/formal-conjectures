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
# Self-similar hereditarily just infinite groups

Kourovka Notebook Problem 20.111 asks whether there is a residually finite hereditarily just
infinite group that admits a self-similar action on a rooted tree and is not linear.

A group is just infinite if it is infinite and every proper quotient is finite. It is
hereditarily just infinite if every finite-index subgroup is just infinite. A self-similar
action on a regular rooted tree is a faithful action by tree automorphisms such that every
section of a group element is again a group element. A group is linear if it embeds into
$\mathrm{GL}_n(K)$ for some field $K$ and some $n$.

The December 2026 Kourovka Notebook lists Problem 20.111 with no solution comment. The same
notebook records that a group is self-similar when it admits a faithful state-closed
representation by automorphisms of a regular rooted tree. The question has since been answered
affirmatively: there is a residually finite hereditarily just infinite group that admits a
self-similar action on a rooted tree and is not linear [Nil26].

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problems 20.111 and 21.41.
- V. Nekrashevych, *Self-similar groups*, Math. Surveys Monogr. **117**, AMS, 2005.
- [Nil26] Nilradical, *Kourovka 20.111*, 2026.
  [result](https://nilradical.ai/results/kourovka-20-111/),
  [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem20111/verification.json).
-/

@[expose] public section

namespace Kourovka.«20_111»

/-- A group is just infinite if it is infinite and every proper quotient is finite. -/
def IsJustInfinite (G : Type*) [Group G] : Prop :=
  Infinite G ∧ ∀ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ → Finite (G ⧸ N)

/-- A group is hereditarily just infinite if every finite-index subgroup is just infinite. -/
def IsHereditarilyJustInfinite (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FiniteIndex → IsJustInfinite H

/-- Vertices of the regular rooted tree of degree $d$ are finite words in a $d$-letter alphabet. -/
abbrev Vertex (d : ℕ) :=
  List (Fin d)

/-- A permutation of the vertices is a tree automorphism if it preserves length and prefixes. -/
def IsTreeAut (d : ℕ) (σ : Equiv.Perm (Vertex d)) : Prop :=
  (∀ v, (σ v).length = v.length) ∧ ∀ v w, v <+: w → σ v <+: σ w

/-- The group of automorphisms of the regular rooted tree of degree $d$. -/
def treeAutGroup (d : ℕ) : Subgroup (Equiv.Perm (Vertex d)) where
  carrier := {σ | IsTreeAut d σ}
  one_mem' := by
    constructor
    · intro v
      rfl
    · intro v w h
      exact h
  mul_mem' := by
    intro σ τ hσ hτ
    constructor
    · intro v
      simp [Equiv.Perm.mul_apply, hσ.1, hτ.1]
    · intro v w h
      exact hσ.2 _ _ (hτ.2 _ _ h)
  inv_mem' := by
    intro σ hσ
    constructor
    · intro v
      have h := hσ.1 (σ⁻¹ v)
      simpa using h.symm
    · intro v w hpref
      let u := (σ⁻¹ w).take v.length
      have hlen_inv : (σ⁻¹ w).length = w.length := by
        have h := hσ.1 (σ⁻¹ w)
        simpa using h.symm
      have hle : v.length ≤ (σ⁻¹ w).length := by
        rw [hlen_inv]
        exact List.IsPrefix.length_le hpref
      have hu_len : u.length = v.length := List.length_take_of_le hle
      have hu_pref : u <+: σ⁻¹ w := List.take_prefix _ _
      have hσu : σ u <+: w := by
        simpa using hσ.2 _ _ hu_pref
      have hσu_len : (σ u).length = v.length := by
        rw [hσ.1, hu_len]
      have hσu_eq : σ u = v := by
        rw [List.prefix_iff_eq_take.mp hσu, List.prefix_iff_eq_take.mp hpref, hσu_len]
      have hu_eq : u = σ⁻¹ v := by
        apply σ.injective
        simpa using hσu_eq
      rwa [hu_eq] at hu_pref

@[category API, AMS 20]
lemma treeAut_append {d : ℕ} (σ : treeAutGroup d) (v w : Vertex d) :
    σ.1 (v ++ w) = σ.1 v ++ (σ.1 (v ++ w)).drop v.length := by
  have hpref : σ.1 v <+: σ.1 (v ++ w) := σ.2.2 _ _ (List.prefix_append v w)
  simpa [σ.2.1 v] using List.prefix_append_drop hpref

/-- The underlying function of the section of a tree automorphism at a vertex. -/
def sectionFun {d : ℕ} (σ : treeAutGroup d) (v : Vertex d) (w : Vertex d) : Vertex d :=
  (σ.1 (v ++ w)).drop v.length

@[category API, AMS 20]
lemma sectionFun_left_inv {d : ℕ} (σ : treeAutGroup d) (v w : Vertex d) :
    sectionFun σ⁻¹ (σ.1 v) (sectionFun σ v w) = w := by
  have happ := treeAut_append σ v w
  have hinv : σ.1⁻¹ (σ.1 v ++ sectionFun σ v w) = v ++ w := by
    unfold sectionFun
    rw [← happ]
    simp
  have hlen : (σ.1 v).length = v.length := σ.2.1 v
  change ((σ.1⁻¹ ((σ.1 v) ++ sectionFun σ v w)).drop (σ.1 v).length) = w
  rw [hinv, hlen, List.drop_left]

/-- The section of a tree automorphism at a vertex. -/
def sectionAt {d : ℕ} (σ : treeAutGroup d) (v : Vertex d) : Equiv.Perm (Vertex d) where
  toFun := sectionFun σ v
  invFun := sectionFun σ⁻¹ (σ.1 v)
  left_inv := sectionFun_left_inv σ v
  right_inv w := by
    have h := sectionFun_left_inv σ⁻¹ (σ.1 v) w
    -- sectionFun (σ⁻¹)⁻¹ (σ⁻¹ (σ v)) (sectionFun σ⁻¹ (σ v) w) = w
    simpa using h

/-- A group admits a self-similar action on a regular rooted tree if, for some degree at least
$2$, it embeds into the tree automorphism group and is closed under taking sections. -/
def HasSelfSimilarAction (G : Type*) [Group G] : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧
    ∃ φ : G →* treeAutGroup d, Function.Injective φ ∧
      ∀ g : G, ∀ v : Vertex d,
        ∃ h : G, (φ h).1 = sectionAt (φ g) v

/-- A group is linear if it embeds into $\mathrm{GL}_n(K)$ for some field $K$ and some $n$. -/
def IsLinear (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (n : ℕ)
    (f : G →* Matrix.GeneralLinearGroup (Fin n) K), Function.Injective f

/-- A finite group is not just infinite. -/
@[category test, AMS 20]
theorem not_isJustInfinite_of_finite (G : Type*) [Group G] [Finite G] : ¬ IsJustInfinite G := by
  intro h
  have := h.1
  exact not_finite G

/-- The identity permutation is a tree automorphism. -/
@[category test, AMS 20]
theorem isTreeAut_one (d : ℕ) : IsTreeAut d 1 :=
  (treeAutGroup d).one_mem

/-- The section of the identity automorphism is the identity. -/
@[category test, AMS 20]
theorem sectionAt_one (d : ℕ) (v : Vertex d) : sectionAt (1 : treeAutGroup d) v = 1 := by
  ext w
  simp [sectionAt, sectionFun]

/-- The trivial group is linear. -/
@[category test, AMS 20]
theorem isLinear_punit : IsLinear PUnit := by
  refine ⟨ℚ, inferInstance, 1, 1, ?_⟩
  intro a b _
  exact Subsingleton.elim _ _

/-- The trivial group admits a self-similar action on the binary rooted tree. -/
@[category test, AMS 20]
theorem hasSelfSimilarAction_punit : HasSelfSimilarAction PUnit := by
  refine ⟨2, le_rfl, 1, ?_, ?_⟩
  · intro a b _
    exact Subsingleton.elim _ _
  · intro g v
    refine ⟨1, ?_⟩
    simp [sectionAt_one]

/--
Are there residually finite hereditarily just infinite groups admitting a self-similar action
on a rooted tree that are not linear?

The answer is yes [Nil26].
-/
@[category research solved, question, AMS 20]
theorem kourovka_20_111 :
    ∃ (G : Type) (_ : Group G),
      Group.ResiduallyFinite G ∧ IsHereditarilyJustInfinite G ∧
        HasSelfSimilarAction G ∧ ¬ IsLinear G := by
  sorry

end Kourovka.«20_111»
